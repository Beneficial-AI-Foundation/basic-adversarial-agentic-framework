# The OS dependent installation script of Linux, for install.sh.
#
# The script installs through apt-get, so it serves the distributions with
# that command, such as Ubuntu and Debian. On another distribution it checks
# and reports, but it installs nothing.
#
# The universal requirements have two sources.
#   The packages of the distribution provide git, cc, libcurl with its
#   headers and curl-config, python3 and openssl. The command apt-get installs
#   them under sudo, without a question.
#   The installer of elan provides elan, lake and lean.
#
# The definition curlLinkArgs of lakefile.lean asks
# `cc -print-file-name=libcurl.so` for the file of libcurl. The package
# libcurl4-openssl-dev provides that file, with curl-config.
#
# The script records each package that apt-get installed for a requirement,
# in the file ~/.adversarial-install.apt. The removal takes away those
# packages alone.
#
# The virtual machine has no display. A Linux guest of Lima runs without one,
# and every step of this script runs without a dialog.
#
# The file install/os/linux.md records the runs that tested this script.

# The image of the virtual machine of Linux, for the option --vm of
# install.sh. The template ubuntu-24.04 of Lima holds Ubuntu 24.04.
os_vm_image() {
  case $1 in
    lima) echo "template:ubuntu-24.04" ;;
  esac
}

LINUX_ELAN_INSTALLER=https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh
LINUX_APT_RECORD=${INSTALL_STATE_FILE:-$HOME/.adversarial-install}.apt
LINUX_APT_UPDATED=0

# Prints the packages of the requirement $1.
linux_packages() {
  case $1 in
    git) echo "git" ;;
    cc) echo "gcc libc6-dev" ;;
    libcurl) echo "libcurl4-openssl-dev" ;;
    python3) echo "python3" ;;
    openssl) echo "openssl" ;;
  esac
}

linux_has_apt() {
  command -v apt-get > /dev/null 2>&1 && command -v dpkg-query > /dev/null 2>&1
}

os_install_plan() {
  case $1 in
    elan) echo "download the installer of elan from $LINUX_ELAN_INSTALLER and run it" ;;
    git|cc|libcurl|python3|openssl)
      if linux_has_apt; then
        echo "install $(linux_packages "$1" | sed 's/ / and /g'), through apt-get under sudo"
      else
        echo "none. This script installs through apt-get, which this distribution lacks"
      fi ;;
    lima) echo "none. See https://lima-vm.io/docs/installation/ for the installation of Lima on Linux" ;;
    *) echo "none" ;;
  esac
}

# Runs a command as root. The user root needs no sudo.
linux_root() {
  if [ "$(id -u)" -eq 0 ]; then "$@"; else sudo "$@"; fi
}

linux_apt_get() {
  linux_root env DEBIAN_FRONTEND=noninteractive apt-get -o DPkg::Lock::Timeout=300 "$@"
}

# Prints the installed packages, one per line, in sorted order.
linux_installed_packages() {
  dpkg-query -W -f '${db:Status-Abbrev} ${binary:Package}\n' 2> /dev/null |
    awk '$1 == "ii" { print $2 }' | LC_ALL=C sort
}

# Installs the packages after $1 for the requirement $1. The function records
# each package that apt-get installed, with the requirement.
linux_apt_install() {
  linux_requirement=$1; shift
  if ! linux_has_apt; then
    echo "    This distribution lacks apt-get. Install the tool with its own package manager."
    return 1
  fi
  if [ "$LINUX_APT_UPDATED" -eq 0 ]; then
    linux_apt_get update -q || { echo "    The command 'apt-get update' failed."; return 1; }
    LINUX_APT_UPDATED=1
  fi
  linux_before=$(mktemp "${TMPDIR:-/tmp}/packages-before.XXXXXX") || return 1
  linux_after=$(mktemp "${TMPDIR:-/tmp}/packages-after.XXXXXX") || return 1
  linux_installed_packages > "$linux_before"
  linux_apt_get install -y -q --no-install-recommends "$@"
  linux_code=$?
  linux_installed_packages > "$linux_after"
  LC_ALL=C comm -13 "$linux_before" "$linux_after" |
    sed "s/^/$linux_requirement /" >> "$LINUX_APT_RECORD"
  rm -f "$linux_before" "$linux_after"
  return "$linux_code"
}

# Downloads the address $1 to the file $2, with curl or else with wget.
linux_fetch() {
  if command -v curl > /dev/null 2>&1; then
    curl -sSf --max-time 60 -o "$2" "$1"
  elif command -v wget > /dev/null 2>&1; then
    wget -q -T 60 -O "$2" "$1"
  else
    return 1
  fi
}

# The prerequisites of the installation itself. The packages need apt-get
# and the rights of root. The installer of elan needs a download command and
# a network connection to its host.
os_install_prerequisites() {
  linux_needs_packages=0
  linux_needs_elan=0
  for linux_requirement in "$@"; do
    case $linux_requirement in
      elan) linux_needs_elan=1 ;;
      git|cc|libcurl|python3|openssl) linux_needs_packages=1 ;;
    esac
  done
  if [ "$linux_needs_packages" -eq 1 ]; then
    linux_has_apt \
      || echo "the commands apt-get and dpkg-query, with which this script installs packages"
    [ "$(id -u)" -eq 0 ] || command -v sudo > /dev/null 2>&1 \
      || echo "the command sudo, or a run as the user root"
  fi
  if [ "$linux_needs_elan" -eq 1 ]; then
    if ! command -v curl > /dev/null 2>&1 && ! command -v wget > /dev/null 2>&1; then
      echo "the command curl or wget, for the download of the installer of elan"
    elif ! linux_fetch "$LINUX_ELAN_INSTALLER" /dev/null 2> /dev/null; then
      echo "a network connection to raw.githubusercontent.com, the host of the installer of elan"
    fi
  fi
}

linux_install_elan() {
  linux_installer=$(mktemp "${TMPDIR:-/tmp}/elan-init.XXXXXX") || return 1
  if ! linux_fetch "$LINUX_ELAN_INSTALLER" "$linux_installer"; then
    echo "    The download of the installer of elan failed."
    rm -f "$linux_installer"
    return 1
  fi
  sh "$linux_installer" -y --default-toolchain none
  linux_code=$?
  rm -f "$linux_installer"
  return "$linux_code"
}

os_install() {
  case $1 in
    elan) linux_install_elan ;;
    git|cc|libcurl|python3|openssl)
      # shellcheck disable=SC2046
      linux_apt_install "$1" $(linux_packages "$1") ;;
    lima)
      echo "    This script installs no Lima on Linux. See https://lima-vm.io/docs/installation/."
      return 1 ;;
    *) return 1 ;;
  esac
}

# Prints the packages that the record holds for the requirement $1.
linux_recorded_packages() {
  awk -v requirement="$1" '$1 == requirement { print $2 }' "$LINUX_APT_RECORD" 2> /dev/null
}

os_uninstall_plan() {
  case $1 in
    elan) echo "run 'elan self uninstall', which removes ~/.elan and the lines of elan in the shell profiles" ;;
    git|cc|libcurl|python3|openssl)
      linux_plan=$(linux_recorded_packages "$1" | tr '\n' ' ')
      if [ -n "$linux_plan" ]; then
        echo "remove the packages that apt-get installed for it, under sudo. They are ${linux_plan% }"
      else
        echo "none. apt-get installed no package for it"
      fi ;;
    *) echo "none" ;;
  esac
}

# Removes the packages that the record holds for the requirement $1. The
# function refuses a removal that would take away a package outside the
# record, which is a package that depends on a recorded one.
linux_apt_uninstall() {
  linux_packages_recorded=$(linux_recorded_packages "$1" | tr '\n' ' ')
  if [ -z "$linux_packages_recorded" ]; then return 0; fi
  # shellcheck disable=SC2086
  linux_foreign=$(linux_apt_get -s remove --purge $linux_packages_recorded 2> /dev/null |
    awk '$1 == "Remv" || $1 == "Purg" { print $2 }' | LC_ALL=C sort -u |
    while read -r linux_package; do
      awk '{ print $2 }' "$LINUX_APT_RECORD" | sed 's/:.*$//' | grep -qx "${linux_package%%:*}" \
        || printf '%s ' "$linux_package"
    done)
  if [ -n "$linux_foreign" ]; then
    echo "    The removal would also take away packages that this script did not install. They are ${linux_foreign% }."
    return 1
  fi
  # shellcheck disable=SC2086
  linux_apt_get remove -y -q --purge $linux_packages_recorded || return 1
  linux_rest=$(mktemp "${TMPDIR:-/tmp}/packages-rest.XXXXXX") || return 1
  awk -v requirement="$1" '$1 != requirement' "$LINUX_APT_RECORD" > "$linux_rest"
  if [ -s "$linux_rest" ]; then
    cat "$linux_rest" > "$LINUX_APT_RECORD"
  else
    rm -f "$LINUX_APT_RECORD"
  fi
  rm -f "$linux_rest"
}

linux_uninstall_elan() {
  if elan --version > /dev/null 2>&1; then
    elan self uninstall -y > /dev/null 2>&1
  fi
  rm -rf "${ELAN_HOME:-$HOME/.elan}"
  [ ! -d "${ELAN_HOME:-$HOME/.elan}" ]
}

os_uninstall() {
  case $1 in
    elan) linux_uninstall_elan ;;
    git|cc|libcurl|python3|openssl) linux_apt_uninstall "$1" ;;
    *) return 1 ;;
  esac
}

os_diagnose() {
  if grep -q -e "unable to find library -lcurl" -e "undefined symbol: curl_" "$1"; then
    linux_libcurl=$(cc -print-file-name=libcurl.so 2> /dev/null)
    case $linux_libcurl in
      /*)
        diagnosis "On Linux the link arguments hold the file of libcurl, which cc reports as $linux_libcurl. Lake computed them at a time when cc reported no file." \
          "Run 'lake -R build $BUILD_TARGETS', so that Lake asks cc again." ;;
      *)
        diagnosis "On Linux the link arguments hold the file of libcurl, and 'cc -print-file-name=libcurl.so' reports none now." \
          "Install the package libcurl4-openssl-dev, then run 'lake -R build $BUILD_TARGETS'." ;;
    esac
  fi
}
