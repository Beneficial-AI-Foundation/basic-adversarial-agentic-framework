#!/bin/sh
# The install script of the package. It is the same on every operating system.
#
# The script has four phases.
#   1. It checks the environment. The requirements below hold on every system.
#      The OS dependent installation script of the operating system may add
#      requirements of its own.
#   2. With unmet requirements, it shows the plan of the OS dependent
#      installation script. It checks the prerequisites of the installation
#      itself, then asks whether to install the tools or to cancel.
#   3. It builds the package. A failed build ends with a report that holds a
#      diagnosis and a course of action.
#   4. After a successful build it runs the tests.
#
# The OS dependent installation script of an operating system is the file
# install/os/<name>.sh. The file install/os/template.sh states the functions
# that an OS dependent installation script defines.
#
# With the option --vm the script runs itself inside a virtual machine of the
# system, so that the host stays unchanged. The OS dependent installation
# script of the system states the image of its machine. A provider of virtual
# machines is the file install/vm/<name>.sh, whose functions
# install/vm/template.sh states. The provider is the test environment of the
# package. The script checks it, offers to install it through the OS dependent
# installation script of the host, and prints its configuration.
#
# With the option --uninstall the script removes the tools that it installed
# itself, and nothing else. The file ~/.adversarial-install records them.
#
# Usage: sh install.sh [--check] [--yes] [--uninstall] [--os <name>]
#                      [--vm] [--vm-reuse] [--vm-reset] [--vm-delete] [--help]
#
# Exit codes: 0 success, 1 the environment or the virtual machine is not
# ready, 2 cancelled, 3 the build failed, 4 the tests failed, 64 wrong usage.

set -u

ROOT=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
OS_DIR=${INSTALL_OS_DIR:-$ROOT/install/os}
VM_DIR=${INSTALL_VM_DIR:-$ROOT/install/vm}
VM_PROVIDER=${INSTALL_VM:-lima}
BUILD_TARGETS="prove scenarios"

# The requirements that hold on every operating system.
UNIVERSAL_REQUIREMENTS="git elan cc libcurl python3 openssl"

# The lowest version number of libcurl, as `curl-config --vernum` prints it.
# The option CURLOPT_PROTOCOLS_STR of lean-aibackend needs libcurl 7.85.0.
LIBCURL_MIN_VERNUM=075500

CHECK_ONLY=0
ASSUME_YES=0
USE_VM=0
UNINSTALL=0
VM_REUSE=0
VM_RESET=0
VM_DELETE=0
OS_OPTION=

usage() {
  cat <<EOF
Usage: sh install.sh [--check] [--yes] [--uninstall] [--os <name>]
                     [--vm] [--vm-reuse] [--vm-reset] [--vm-delete] [--help]

  --check       Check the environment and stop. The exit code is 0 when the
                environment is ready.
  --yes         Install the missing tools without a question.
  --uninstall   Remove the tools that this script installed, and stop. The
                script removes no tool that existed before.
  --os <name>   Select the system, for instance macos. Without the option the
                script detects the system.
  --vm          Run the script inside a new virtual machine of the system.
                The host stays unchanged. The variable INSTALL_VM selects
                the provider, which is lima by default.
  --vm-reuse    With --vm, use the existing virtual machine when one exists.
  --vm-reset    With --vm, remove at the end the tools that the script
                installed in the virtual machine, then shut it down.
  --vm-delete   With --vm, delete the virtual machine at the end.
  --help        Print this text.

Without an option the script checks the environment, offers to install the
missing tools, builds the package and runs the tests.
EOF
}

while [ $# -gt 0 ]; do
  case $1 in
    --check) CHECK_ONLY=1 ;;
    --yes) ASSUME_YES=1 ;;
    --uninstall) UNINSTALL=1 ;;
    --vm) USE_VM=1 ;;
    --vm-reuse) VM_REUSE=1 ;;
    --vm-reset) VM_RESET=1 ;;
    --vm-delete) VM_DELETE=1 ;;
    --os) [ $# -ge 2 ] || { usage >&2; exit 64; }; OS_OPTION=$2; shift ;;
    --help|-h) usage; exit 0 ;;
    *) usage >&2; exit 64 ;;
  esac
  shift
done

# ---------------------------------------------------------------- output

if [ -t 1 ] && [ -z "${NO_COLOR:-}" ]; then
  BOLD=$(printf '\033[1m'); RED=$(printf '\033[31m'); GREEN=$(printf '\033[32m')
  YELLOW=$(printf '\033[33m'); RESET=$(printf '\033[0m')
else
  BOLD=; RED=; GREEN=; YELLOW=; RESET=
fi

heading() { printf '\n%s== %s ==%s\n' "$BOLD" "$1" "$RESET"; }
ok() { printf '  %sok%s       %s\n' "$GREEN" "$RESET" "$1"; }
missing() { printf '  %smissing%s  %s\n' "$RED" "$RESET" "$1"; }
note() { printf '  %s\n' "$1"; }

has_function() { command -v "$1" > /dev/null 2>&1; }

# ---------------------------------------------------------------- system

detect_os() {
  if [ -n "$OS_OPTION" ]; then printf '%s\n' "$OS_OPTION"; return; fi
  if [ -n "${INSTALL_OS:-}" ]; then printf '%s\n' "$INSTALL_OS"; return; fi
  case $(uname -s) in
    Darwin) echo macos ;;
    Linux) echo linux ;;
    MINGW*|MSYS*|CYGWIN*) echo windows ;;
    *) echo unknown ;;
  esac
}

OS=$(detect_os)
case $OS in
  *[!a-z0-9_]*|'') echo "install.sh: the system name '$OS' is not valid" >&2; exit 64 ;;
esac

# The system of the host. With the option --vm the system $OS is the one of
# the virtual machine, and the host installs the provider.
HOST_OS=$(OS_OPTION=; detect_os)
case $HOST_OS in
  *[!a-z0-9_]*|'') echo "install.sh: the system name '$HOST_OS' is not valid" >&2; exit 64 ;;
esac

# The OS dependent installation script of this shell. It is the one of the
# host with the option --vm.
if [ "$USE_VM" -eq 1 ]; then LOCAL_OS=$HOST_OS; else LOCAL_OS=$OS; fi
HAVE_OS_SCRIPT=0
if [ -f "$OS_DIR/$LOCAL_OS.sh" ]; then
  # shellcheck disable=SC1090
  . "$OS_DIR/$LOCAL_OS.sh"
  HAVE_OS_SCRIPT=1
fi

# elan installs its commands here. A shell that started before the
# installation of elan does not have the directory on its PATH.
add_elan_to_path() {
  elan_bin=${ELAN_HOME:-$HOME/.elan}/bin
  if [ -d "$elan_bin" ]; then
    case ":$PATH:" in
      *":$elan_bin:"*) ;;
      *) PATH=$elan_bin:$PATH; export PATH ;;
    esac
  fi
}

# ---------------------------------------------------------------- requirements

# The title of a requirement.
requirement_title() {
  case $1 in
    git) echo "git, with which Lake fetches lean-aibackend" ;;
    elan) echo "elan, with lake and lean on the PATH" ;;
    cc) echo "a C compiler, as cc" ;;
    libcurl) echo "libcurl 7.85.0 or later with TLS support, its headers and curl-config" ;;
    python3) echo "python3 with the ssl module" ;;
    openssl) echo "openssl" ;;
    *) if has_function os_requirement_title; then os_requirement_title "$1"; else echo "$1"; fi ;;
  esac
}

# Checks one requirement. A failed check prints its reason and returns 1.
requirement_check() {
  case $1 in
    git)
      git --version > /dev/null 2>&1 || { echo "the command git is not available"; return 1; } ;;
    elan)
      elan --version > /dev/null 2>&1 || { echo "the command elan is not available"; return 1; }
      command -v lake > /dev/null 2>&1 || { echo "the command lake is not on the PATH"; return 1; }
      command -v lean > /dev/null 2>&1 || { echo "the command lean is not on the PATH"; return 1; } ;;
    cc)
      cc --version > /dev/null 2>&1 || { echo "the command cc is not available"; return 1; } ;;
    libcurl)
      curl-config --version > /dev/null 2>&1 || { echo "the command curl-config is not available"; return 1; }
      curl-config --features 2> /dev/null | grep -qx 'SSL' \
        || { echo "curl-config reports a libcurl without TLS support"; return 1; }
      vernum=$(curl-config --vernum 2> /dev/null)
      case $vernum in
        [0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f][0-9a-f]) ;;
        *) echo "curl-config prints the version number '$vernum', which has no known form"; return 1 ;;
      esac
      lowest=$(printf '%s\n%s\n' "$vernum" "$LIBCURL_MIN_VERNUM" | LC_ALL=C sort | head -n 1)
      [ "$lowest" = "$LIBCURL_MIN_VERNUM" ] \
        || { echo "libcurl has the version number $vernum, below $LIBCURL_MIN_VERNUM"; return 1; } ;;
    python3)
      python3 -I -c "import ssl" > /dev/null 2>&1 \
        || { echo "the command python3 is not available, or it has no ssl module"; return 1; } ;;
    openssl)
      openssl version > /dev/null 2>&1 || { echo "the command openssl is not available"; return 1; } ;;
    *)
      if has_function os_check; then os_check "$1"; else echo "no check exists for $1"; return 1; fi ;;
  esac
}

all_requirements() {
  printf '%s' "$UNIVERSAL_REQUIREMENTS"
  if has_function os_requirements; then printf ' %s' "$(os_requirements)"; fi
  printf '\n'
}

# Checks every requirement. It sets MISSING to the unmet ones.
check_environment() {
  MISSING=
  for id in $(all_requirements); do
    if reason=$(requirement_check "$id"); then
      ok "$(requirement_title "$id")"
    else
      missing "$(requirement_title "$id")"
      note "         $reason"
      MISSING="$MISSING $id"
    fi
  done
  MISSING=${MISSING# }
}

# ---------------------------------------------------------------- installation

install_plan() {
  if has_function os_install_plan; then os_install_plan "$1"; else echo "the OS dependent installation script states no plan"; fi
}

# The file that records the tools that this script installed.
STATE_FILE=${INSTALL_STATE_FILE:-$HOME/.adversarial-install}

record_installed() {
  grep -qx "$1" "$STATE_FILE" 2> /dev/null || printf '%s\n' "$1" >> "$STATE_FILE"
}

# Asks the question $1, which is about the installation by default. The
# answer comes from the standard input.
confirm_installation() {
  [ "$ASSUME_YES" -eq 1 ] && return 0
  printf '\n%s [y/N] ' "${1:-Install these tools now?}"
  answer=
  read -r answer || answer=
  case $answer in
    y|Y|yes|Yes|YES) return 0 ;;
    *) return 1 ;;
  esac
}

install_missing() {
  heading "Missing tools"
  if [ "$HAVE_OS_SCRIPT" -eq 0 ]; then
    note "No OS dependent installation script exists for the system '$OS', so this script cannot install a tool here."
    note "Install the tools above, then run this script again."
    exit 1
  fi
  if ! has_function os_install; then
    note "The OS dependent installation script of the system '$OS' installs no tool."
    note "Install the tools above, then run this script again."
    exit 1
  fi
  for id in $MISSING; do
    printf '  %s%s%s\n' "$BOLD" "$(requirement_title "$id")" "$RESET"
    note "    plan: $(install_plan "$id")"
  done
  # The installation has prerequisites of its own, such as a package manager
  # or a network connection. The script checks them before any installation.
  if has_function os_install_prerequisites; then
    # shellcheck disable=SC2086
    unmet=$(os_install_prerequisites $MISSING)
    if [ -n "$unmet" ]; then
      heading "Prerequisites of the installation"
      printf '%s\n' "$unmet" | while IFS= read -r line; do missing "$line"; done
      printf '\n'
      note "The installation needs the items above, and this script does not install them."
      note "The script installed nothing. Provide the items, then run this script again."
      exit 1
    fi
  fi
  if [ "$CHECK_ONLY" -eq 1 ]; then exit 1; fi
  if ! confirm_installation; then
    printf '\n'
    note "Cancelled. The script installed nothing and built nothing."
    exit 2
  fi

  heading "Installation"
  for id in $MISSING; do
    printf '  %sinstalling%s %s\n' "$YELLOW" "$RESET" "$(requirement_title "$id")"
    # The record comes first, so that the option --uninstall also removes
    # what an interrupted installation left behind.
    record_installed "$id"
    if ! os_install "$id"; then
      note "  the installation of $id reported a failure"
    fi
  done
  add_elan_to_path

  heading "Environment after the installation"
  check_environment
  if [ -n "$MISSING" ]; then
    printf '\n'
    note "The environment is still not ready. The requirements above remain unmet."
    note "Read the output of the installation, repair its cause, then run this script again."
    exit 1
  fi
}

# ---------------------------------------------------------------- removal

# Removes the tools that this script installed, then exits. A tool that
# existed before the script stays.
uninstall_tools() {
  heading "Tools that this script installed on the system '$OS'"
  ids=$(sort -u "$STATE_FILE" 2> /dev/null)
  if [ -z "$ids" ]; then
    note "This script installed no tool here, so it removes nothing."
    exit 0
  fi
  if ! has_function os_uninstall; then
    note "The OS dependent installation script of the system '$OS' removes no tool."
    exit 1
  fi
  for id in $ids; do
    printf '  %s%s%s\n' "$BOLD" "$(requirement_title "$id")" "$RESET"
    if has_function os_uninstall_plan; then note "    plan: $(os_uninstall_plan "$id")"; fi
  done
  if ! confirm_installation "Remove these tools now?"; then
    printf '\n'
    note "Cancelled. The script removed nothing."
    exit 2
  fi

  heading "Removal"
  remaining=
  for id in $ids; do
    printf '  %sremoving%s %s\n' "$YELLOW" "$RESET" "$(requirement_title "$id")"
    if ! os_uninstall "$id"; then
      note "  the removal of $id reported a failure"
      remaining="$remaining $id"
    fi
  done
  rm -f "$STATE_FILE"
  for id in $remaining; do record_installed "$id"; done

  heading "Environment after the removal"
  check_environment
  if [ -n "$remaining" ]; then
    printf '\n'
    note "The removal is not complete. These tools remain.$remaining"
    exit 1
  fi
  exit 0
}

# ---------------------------------------------------------------- build

# Runs a command. The output goes to the terminal and to the file $1.
run_logged() {
  log=$1; shift
  rc_file=$log.rc
  { "$@" 2>&1; echo $? > "$rc_file"; } | tee "$log"
  rc=$(cat "$rc_file" 2> /dev/null || echo 1)
  rm -f "$rc_file"
  return "$rc"
}

DIAGNOSES=0
diagnosis() {
  DIAGNOSES=$((DIAGNOSES + 1))
  printf '  %s%d. %s%s\n' "$BOLD" "$DIAGNOSES" "$1" "$RESET"
  printf '     Action. %s\n' "$2"
}

# The diagnoses that hold on every system. Each one matches a text of the log.
diagnose_build() {
  log=$1
  if grep -q -e "could not execute external process 'git'" -e "external command 'git' exited" "$log"; then
    diagnosis "Lake could not fetch lean-aibackend with git." \
      "Verify that git runs and that the network reaches github.com, then run this script again."
  fi
  if grep -q -e "unable to find library -lcurl" -e "library not found for -lcurl" "$log"; then
    diagnosis "The linker did not find the library libcurl." \
      "Install the development files of libcurl. When curl-config already works, the link arguments of lakefile.lean do not name the libcurl of this system."
  fi
  if grep -q "undefined symbol: curl_" "$log"; then
    diagnosis "The link step ran without the library libcurl." \
      "Run 'lake -R build $BUILD_TARGETS', so that Lake computes the link arguments again."
  fi
  if grep -q "compiled configuration is invalid" "$log"; then
    diagnosis "The compiled configuration of Lake is invalid." \
      "Run 'lake -R build $BUILD_TARGETS' once."
  fi
  if grep -q "the environment check failed" "$log"; then
    diagnosis "The environment check of lean-aibackend failed. $(grep -m 1 'the environment check failed' "$log" | sed 's/^.*the environment check failed\.* *//')" \
      "Install the tool that the report states, then run this script again."
  fi
  if grep -q -i -e "could not resolve host" -e "failed to connect" -e "unable to access" "$log"; then
    diagnosis "A download failed, since the network did not answer." \
      "Verify the network connection, then run this script again."
  fi
  if grep -q -i "no space left on device" "$log"; then
    diagnosis "The disk is full." "Free disk space, then run this script again."
  fi
  if has_function os_diagnose; then os_diagnose "$log"; fi
  if [ "$DIAGNOSES" -eq 0 ]; then
    diagnosis "No known cause matches the log." \
      "Read the first errors above and the full log. The command 'lake build -v $BUILD_TARGETS' prints each command of the build."
  fi
}

build_report() {
  log=$1; code=$2
  heading "Build report"
  printf '  %sResult%s   the build failed, with the exit code %s\n' "$RED" "$RESET" "$code"
  targets=$(sed -n '/Some required targets logged failures/,$p' "$log" | sed -n 's/^- //p' | tr '\n' ' ')
  [ -n "$targets" ] && note "Targets  $targets"
  printf '\n  %sFirst errors%s\n' "$BOLD" "$RESET"
  if grep -q "error" "$log"; then
    grep "error" "$log" | head -n 8 | sed 's/^/    /'
  else
    tail -n 8 "$log" | sed 's/^/    /'
  fi
  printf '\n  %sDiagnosis and course of action%s\n' "$BOLD" "$RESET"
  diagnose_build "$log"
  printf '\n'
  note "Full log $log"
}

test_report() {
  log=$1; code=$2
  heading "Test report"
  printf '  %sResult%s   the tests failed, with the exit code %s\n' "$RED" "$RESET" "$code"
  printf '\n  %sLast lines of the tests%s\n' "$BOLD" "$RESET"
  tail -n 12 "$log" | sed 's/^/    /'
  printf '\n  %sCourse of action%s\n' "$BOLD" "$RESET"
  note "The build succeeded, so the tools of the build are in place."
  note "Read the lines that start with FAIL in the full log, then run 'lake test' again."
  printf '\n'
  note "Full log $log"
}

# ---------------------------------------------------------------- virtual machine

vm_failure() {
  printf '\n'
  note "$1"
  exit 1
}

# Writes the source of the package to the archive $1. Inside a git repository
# the archive holds the tracked files and the new files that git does not
# ignore. Elsewhere it holds every file outside .lake and .git.
# The archive holds no extended attribute, since the tar of another system
# reports each one as an unknown keyword.
archive_source() {
  list=$1.list
  if [ "$(git -C "$ROOT" rev-parse --is-inside-work-tree 2> /dev/null)" = true ]; then
    (cd "$ROOT" && git ls-files -co --exclude-standard) | while IFS= read -r f; do
      [ -e "$ROOT/$f" ] && printf '%s\n' "$f"
    done > "$list"
    tar --no-xattrs -cf "$1" -C "$ROOT" -T "$list"
  else
    tar --no-xattrs -cf "$1" -C "$ROOT" --exclude ./.lake --exclude ./.git .
  fi
}

# Makes the provider ready on the host. The provider is the test environment
# of the package. The OS dependent installation script of the host installs
# it, after a question.
prepare_provider() {
  heading "Test environment of the host '$HOST_OS'"
  if reason=$(vm_provider_check); then
    ok "$(vm_title)"
    return 0
  fi
  missing "$(vm_title)"
  note "         $reason"
  if [ "$HAVE_OS_SCRIPT" -eq 0 ] || ! has_function os_install; then
    vm_failure "The host '$HOST_OS' has no OS dependent installation script that installs the provider. Install it, then run this script again."
  fi
  note "         plan: $(install_plan "$VM_PROVIDER")"
  if [ "$CHECK_ONLY" -eq 1 ]; then exit 1; fi
  if ! confirm_installation; then
    printf '\n'
    note "Cancelled. The script installed nothing and created no virtual machine."
    exit 2
  fi
  printf '  %sinstalling%s %s\n' "$YELLOW" "$RESET" "$(vm_title)"
  record_installed "$VM_PROVIDER"
  if ! os_install "$VM_PROVIDER"; then
    note "  the installation of $VM_PROVIDER reported a failure"
  fi
  reason=$(vm_provider_check) || vm_failure "The provider '$VM_PROVIDER' is still not ready. $reason"
  ok "$(vm_title)"
}

# Runs this script inside a virtual machine of the system, then exits with
# the exit code of that run.
run_in_vm() {
  case $VM_PROVIDER in
    *[!a-z0-9_]*|'') echo "install.sh: the provider name '$VM_PROVIDER' is not valid" >&2; exit 64 ;;
  esac
  heading "Virtual machine of the system '$OS'"
  [ -f "$VM_DIR/$VM_PROVIDER.sh" ] \
    || vm_failure "No provider of virtual machines has the name '$VM_PROVIDER'."
  # shellcheck disable=SC1090
  . "$VM_DIR/$VM_PROVIDER.sh"
  [ -f "$OS_DIR/$OS.sh" ] \
    || vm_failure "The system '$OS' has no OS dependent installation script, so it states no virtual machine."
  # A subshell reads the OS dependent installation script of the system of the
  # machine, so that its functions do not replace those of the host.
  image=$(
    unset -f os_vm_image 2> /dev/null
    # shellcheck disable=SC1090
    . "$OS_DIR/$OS.sh"
    if has_function os_vm_image; then os_vm_image "$VM_PROVIDER"; fi
  )
  [ -n "$image" ] \
    || vm_failure "The OS dependent installation script of '$OS' states no virtual machine for the provider '$VM_PROVIDER'."

  name=adversarial-install-$(printf '%s' "$OS" | tr '_' '-')
  note "provider $VM_PROVIDER"
  note "image    $image"
  note "name     $name"
  vm_configuration | sed 's/^/  /'

  prepare_provider

  if [ "$VM_REUSE" -eq 1 ] && vm_exists "$name"; then
    note "The virtual machine exists, so this run uses it."
    vm_start "$name" < /dev/null || vm_failure "The provider could not start the virtual machine."
  else
    note "Creating the virtual machine. The host shares no directory with it."
    vm_create "$name" "$image" < /dev/null || vm_failure "The provider could not create the virtual machine."
  fi

  # The standard input holds the answers of the user for the run inside the
  # machine. The calls of the provider before that run must not read it.
  TMP_BASE=${TMPDIR:-/tmp}
  work=$(mktemp -d "${TMP_BASE%/}/adversarial-vm.XXXXXX") || exit 1
  archive_source "$work/source.tar" || vm_failure "The archive of the source failed."
  # The machine may hold the archive of an earlier run. A copy tool that
  # compares the size and the time of a file, such as rsync, keeps an old
  # archive of the same size and of the same second. Hence the removal.
  vm_run "$name" "rm -f adversarial-source.tar" < /dev/null > /dev/null 2>&1
  vm_put "$name" "$work/source.tar" "adversarial-source.tar" < /dev/null \
    || vm_failure "The copy of the source into the virtual machine failed."
  rm -rf "$work"
  vm_run "$name" "rm -rf adversarial && mkdir adversarial && tar -xf adversarial-source.tar -C adversarial" < /dev/null \
    || vm_failure "The virtual machine could not unpack the source."

  inner=" --os $OS"
  [ "$CHECK_ONLY" -eq 1 ] && inner="$inner --check"
  [ "$ASSUME_YES" -eq 1 ] && inner="$inner --yes"
  [ "$UNINSTALL" -eq 1 ] && inner="$inner --uninstall"
  heading "Run inside the virtual machine"
  vm_run "$name" "cd adversarial && sh install.sh$inner"
  code=$?

  heading "Virtual machine after the run"
  note "The run inside the virtual machine ended with the exit code $code."
  if [ "$VM_DELETE" -eq 1 ]; then
    vm_delete "$name"
    note "The virtual machine '$name' is deleted."
  elif [ "$VM_RESET" -eq 1 ]; then
    note "Removing the tools that the script installed in the virtual machine."
    if vm_run "$name" "cd adversarial && sh install.sh --os $OS --uninstall --yes" > /dev/null 2>&1; then
      note "The virtual machine '$name' holds no tool of the script any more."
    else
      note "The removal inside the virtual machine '$name' is not complete."
    fi
    # The copy of the source and its build leave the machine as well.
    vm_run "$name" "rm -rf adversarial adversarial-source.tar" > /dev/null 2>&1
    if vm_stop "$name"; then
      note "The virtual machine '$name' is shut down."
    else
      note "The provider could not shut the virtual machine '$name' down."
    fi
  else
    vm_describe "$name" | sed 's/^/  /'
  fi
  exit "$code"
}

# ---------------------------------------------------------------- main

if [ "$USE_VM" -eq 1 ]; then
  run_in_vm
fi

add_elan_to_path

if [ "$UNINSTALL" -eq 1 ]; then
  uninstall_tools
fi

heading "Environment of the system '$OS'"
if [ "$HAVE_OS_SCRIPT" -eq 0 ]; then
  note "No OS dependent installation script exists for this system. The check covers the universal requirements only."
fi
check_environment

if [ -n "$MISSING" ]; then
  install_missing
fi

if [ "$CHECK_ONLY" -eq 1 ]; then
  printf '\n'
  note "The environment is ready."
  exit 0
fi

TMP_BASE=${TMPDIR:-/tmp}
LOG_DIR=$(mktemp -d "${TMP_BASE%/}/adversarial-install.XXXXXX") || exit 1
cd "$ROOT" || exit 1

heading "Build"
# shellcheck disable=SC2086
if run_logged "$LOG_DIR/build.log" lake build $BUILD_TARGETS; then
  note "The build succeeded."
else
  code=$?
  build_report "$LOG_DIR/build.log" "$code"
  exit 3
fi

heading "Tests"
if run_logged "$LOG_DIR/test.log" lake test; then
  heading "Result"
  printf '  %sThe package is built and its tests pass.%s\n' "$GREEN" "$RESET"
  note "Logs     $LOG_DIR"
  exit 0
else
  code=$?
  test_report "$LOG_DIR/test.log" "$code"
  exit 4
fi
