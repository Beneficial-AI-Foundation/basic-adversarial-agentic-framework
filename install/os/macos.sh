# The OS dependent installation script of macOS, for install.sh.
#
# On macOS the universal requirements have three sources.
#   The Command Line Tools for Xcode provide git, cc and python3, and the SDK
#   with the libcurl headers. The command `softwareupdate -i` installs them
#   under sudo, without a dialog. The dialog of `xcode-select --install` is
#   the fallback.
#   The system itself provides curl-config and openssl in /usr/bin.
#   The installer of elan provides elan, lake and lean.
#
# The test environment is Lima, which Homebrew installs on a macOS host.
#
# The system has one further requirement. The definition curlLinkArgs of
# lakefile.lean asks `xcrun --show-sdk-path` for the SDK path.
#
# The OS dependent installation script ran on macOS 26.5.1 on arm64, with
# libcurl 8.7.1. The four tests of a system also passed in a new virtual
# machine with macOS 26.6.2. The OS dependent installation script does not
# read the version of macOS, and no run tested another version. The file
# install/os/macos.md records the runs.
#
# The variables below set the wait for the dialog of macOS, in seconds.
#   MACOS_CLT_TIMEOUT   the longest wait, 1800 by default
#   MACOS_CLT_POLL      the pause between two checks, 5 by default

# The image of the virtual machine of macOS, for the option --vm of install.sh.
# The template macos-26 of Lima holds macOS 26, the version of the tested host.
os_vm_image() {
  case $1 in
    lima) echo "template:macos-26" ;;
  esac
}

MACOS_ELAN_INSTALLER=https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh
MACOS_CLT_STATE=untried

os_requirements() {
  echo "xcrun"
}

os_requirement_title() {
  case $1 in
    xcrun) echo "the SDK path of the Command Line Tools for Xcode, through xcrun" ;;
    *) echo "$1" ;;
  esac
}

os_check() {
  case $1 in
    xcrun)
      sdk=$(xcrun --show-sdk-path 2> /dev/null) || { echo "the command xcrun prints no SDK path"; return 1; }
      [ -d "$sdk" ] || { echo "the SDK path '$sdk' of xcrun is not a directory"; return 1; } ;;
    *) echo "macOS has no requirement $1"; return 1 ;;
  esac
}

os_install_plan() {
  case $1 in
    elan) echo "download the installer of elan from $MACOS_ELAN_INSTALLER and run it" ;;
    git|cc|python3|xcrun) echo "install the Command Line Tools for Xcode, through softwareupdate under sudo, or else through the dialog of 'xcode-select --install'" ;;
    lima) echo "install Lima with Homebrew, through 'brew install lima'" ;;
    libcurl|openssl) echo "none. macOS provides this tool in /usr/bin, so the PATH or the version of macOS is the cause" ;;
    *) echo "none" ;;
  esac
}

# Whether the Command Line Tools are in place.
macos_clt_present() {
  xcode-select -p > /dev/null 2>&1 && xcrun --show-sdk-path > /dev/null 2>&1
}

# Runs a command under sudo. A macOS guest of Lima stores the password of its
# user in the file ~/password, which this function passes to sudo. Elsewhere
# sudo asks on the terminal.
macos_sudo() {
  if sudo -n true 2> /dev/null; then
    sudo "$@"
  elif [ -f "$HOME/password" ]; then
    sudo -S -p "" "$@" < "$HOME/password"
  else
    sudo "$@"
  fi
}

# Installs the Command Line Tools through softwareupdate, without a dialog.
# The installer of Homebrew uses the same method. The placeholder file makes
# softwareupdate list the Command Line Tools.
macos_install_clt_headless() {
  placeholder=/tmp/.com.apple.dt.CommandLineTools.installondemand.in-progress
  touch "$placeholder" 2> /dev/null || return 1
  label=$(/usr/sbin/softwareupdate -l 2> /dev/null |
    grep -B 1 -E 'Command Line Tools' |
    awk -F'*' '/^ *\*/ {print $2}' |
    sed -e 's/^ *Label: //' -e 's/^ *//' |
    sort -V | tail -n 1)
  if [ -z "$label" ]; then
    rm -f "$placeholder"
    echo "    softwareupdate lists no Command Line Tools."
    return 1
  fi
  echo "    Installing '$label' through softwareupdate, under sudo."
  macos_sudo /usr/sbin/softwareupdate -i "$label"
  code=$?
  rm -f "$placeholder"
  [ "$code" -eq 0 ] || return 1
  macos_sudo /usr/bin/xcode-select --switch /Library/Developer/CommandLineTools
}

# Installs the Command Line Tools through the dialog of macOS, then waits for
# the end of that installation.
macos_install_clt_dialog() {
  echo "    A dialog of macOS opens. Confirm the installation there. This script waits for its end."
  xcode-select --install > /dev/null 2>&1
  waited=0
  timeout=${MACOS_CLT_TIMEOUT:-1800}
  poll=${MACOS_CLT_POLL:-5}
  while ! macos_clt_present; do
    if [ "$waited" -ge "$timeout" ]; then
      echo "    The Command Line Tools did not appear within $timeout seconds."
      return 1
    fi
    sleep "$poll"
    waited=$((waited + poll))
  done
}

# Installs the Command Line Tools once per run. Several requirements share
# them. The method without a dialog comes first, and the dialog is the
# fallback.
macos_install_clt() {
  case $MACOS_CLT_STATE in
    done) return 0 ;;
    failed) echo "    The installation of the Command Line Tools already failed in this run."; return 1 ;;
  esac
  if macos_clt_present; then
    echo "    The Command Line Tools are already in $(xcode-select -p), so /usr/bin holds this tool."
    echo "    The PATH of this shell probably lacks /usr/bin."
    MACOS_CLT_STATE=failed
    return 1
  fi
  macos_install_clt_headless
  if ! macos_clt_present; then
    echo "    The installation through softwareupdate did not complete."
    macos_install_clt_dialog
  fi
  if macos_clt_present; then
    MACOS_CLT_STATE=done
  else
    MACOS_CLT_STATE=failed
    return 1
  fi
}

macos_install_elan() {
  installer=$(mktemp "${TMPDIR:-/tmp}/elan-init.XXXXXX") || return 1
  if ! curl -sSf -o "$installer" "$MACOS_ELAN_INSTALLER"; then
    echo "    The download of the installer of elan failed."
    rm -f "$installer"
    return 1
  fi
  sh "$installer" -y --default-toolchain none
  code=$?
  rm -f "$installer"
  return "$code"
}

# Installs Lima, the provider of virtual machines of the test environment.
macos_install_lima() {
  if ! brew --version > /dev/null 2>&1; then
    echo "    Homebrew is not available. See https://brew.sh/ for Homebrew, or https://lima-vm.io/ for Lima."
    return 1
  fi
  brew install lima
}

os_install() {
  case $1 in
    elan) macos_install_elan ;;
    lima) macos_install_lima ;;
    git|cc|python3|xcrun) macos_install_clt ;;
    libcurl)
      echo "    macOS provides curl-config in /usr/bin. Add /usr/bin to the PATH."
      echo "    A libcurl below 7.85.0 needs a later version of macOS."
      return 1 ;;
    openssl)
      echo "    macOS provides openssl in /usr/bin. Add /usr/bin to the PATH."
      return 1 ;;
    *) return 1 ;;
  esac
}

os_uninstall_plan() {
  case $1 in
    elan) echo "run 'elan self uninstall', which removes ~/.elan and the lines of elan in the shell profiles" ;;
    git|cc|python3|xcrun) echo "remove the directory /Library/Developer/CommandLineTools, under sudo" ;;
    lima) echo "run 'brew uninstall lima'" ;;
    *) echo "none" ;;
  esac
}

# Removes the Command Line Tools once per run. Several requirements share
# them. The function also removes their package receipts, so that
# softwareupdate offers them again.
macos_uninstall_clt() {
  if [ -d /Library/Developer/CommandLineTools ]; then
    macos_sudo rm -rf /Library/Developer/CommandLineTools || return 1
    for receipt in $(pkgutil --pkgs 2> /dev/null | grep -E '^com\.apple\.pkg\.CLTools_'); do
      macos_sudo pkgutil --forget "$receipt" > /dev/null 2>&1
    done
  fi
  [ ! -d /Library/Developer/CommandLineTools ]
}

macos_uninstall_elan() {
  if elan --version > /dev/null 2>&1; then
    elan self uninstall -y > /dev/null 2>&1
  fi
  rm -rf "${ELAN_HOME:-$HOME/.elan}"
  [ ! -d "${ELAN_HOME:-$HOME/.elan}" ]
}

os_uninstall() {
  case $1 in
    elan) macos_uninstall_elan ;;
    git|cc|python3|xcrun) macos_uninstall_clt ;;
    lima) brew uninstall lima ;;
    *) return 1 ;;
  esac
}

os_diagnose() {
  if grep -q -e "library not found for -lcurl" -e "undefined symbol: curl_" "$1"; then
    if os_check xcrun > /dev/null 2>&1; then
      diagnosis "On macOS the link arguments hold the SDK path of xcrun. Lake computed them at a time when xcrun printed no path." \
        "Run 'lake -R build $BUILD_TARGETS', so that Lake asks xcrun again."
    else
      diagnosis "On macOS the link arguments hold the SDK path of xcrun, which prints none now." \
        "Run 'xcode-select --install', then 'lake -R build $BUILD_TARGETS'."
    fi
  fi
}
