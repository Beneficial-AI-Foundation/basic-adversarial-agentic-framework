#!/bin/sh
# The install script of the package. It is the same on every operating system.
#
# The script has four phases.
#   1. It checks the environment. The requirements below hold on every system.
#      The subscript of the operating system may add requirements of its own.
#   2. With unmet requirements, it shows the plan of the subscript and asks
#      whether to install the tools or to cancel.
#   3. It builds the package. A failed build ends with a report that holds a
#      diagnosis and a course of action.
#   4. After a successful build it runs the tests.
#
# The subscript of an operating system is the file install/os/<name>.sh. The
# file install/os/template.sh states the functions that a subscript defines.
#
# Usage: sh install.sh [--check] [--yes] [--help]
#
# Exit codes: 0 success, 1 the environment is not ready, 2 cancelled,
# 3 the build failed, 4 the tests failed, 64 wrong usage.

set -u

ROOT=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
OS_DIR=${INSTALL_OS_DIR:-$ROOT/install/os}
BUILD_TARGETS="prove scenarios"

# The requirements that hold on every operating system.
UNIVERSAL_REQUIREMENTS="git elan cc libcurl python3 openssl"

# The lowest version number of libcurl, as `curl-config --vernum` prints it.
# The option CURLOPT_PROTOCOLS_STR of lean-aibackend needs libcurl 7.85.0.
LIBCURL_MIN_VERNUM=075500

CHECK_ONLY=0
ASSUME_YES=0

usage() {
  cat <<EOF
Usage: sh install.sh [--check] [--yes] [--help]

  --check   Check the environment and stop. The exit code is 0 when the
            environment is ready.
  --yes     Install the missing tools without a question.
  --help    Print this text.

Without an option the script checks the environment, offers to install the
missing tools, builds the package and runs the tests.
EOF
}

for arg in "$@"; do
  case $arg in
    --check) CHECK_ONLY=1 ;;
    --yes) ASSUME_YES=1 ;;
    --help|-h) usage; exit 0 ;;
    *) usage >&2; exit 64 ;;
  esac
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

HAVE_SUBSCRIPT=0
if [ -f "$OS_DIR/$OS.sh" ]; then
  # shellcheck disable=SC1090
  . "$OS_DIR/$OS.sh"
  HAVE_SUBSCRIPT=1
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
  if has_function os_install_plan; then os_install_plan "$1"; else echo "the subscript states no plan"; fi
}

# Asks whether to install. The answer comes from the standard input.
confirm_installation() {
  [ "$ASSUME_YES" -eq 1 ] && return 0
  printf '\nInstall these tools now? [y/N] '
  answer=
  read -r answer || answer=
  case $answer in
    y|Y|yes|Yes|YES) return 0 ;;
    *) return 1 ;;
  esac
}

install_missing() {
  heading "Missing tools"
  if [ "$HAVE_SUBSCRIPT" -eq 0 ]; then
    note "No subscript exists for the system '$OS', so this script cannot install a tool here."
    note "Install the tools above, then run this script again."
    exit 1
  fi
  if ! has_function os_install; then
    note "The subscript of the system '$OS' installs no tool."
    note "Install the tools above, then run this script again."
    exit 1
  fi
  for id in $MISSING; do
    printf '  %s%s%s\n' "$BOLD" "$(requirement_title "$id")" "$RESET"
    note "    plan: $(install_plan "$id")"
  done
  if [ "$CHECK_ONLY" -eq 1 ]; then exit 1; fi
  if ! confirm_installation; then
    printf '\n'
    note "Cancelled. The script installed nothing and built nothing."
    exit 2
  fi

  heading "Installation"
  for id in $MISSING; do
    printf '  %sinstalling%s %s\n' "$YELLOW" "$RESET" "$(requirement_title "$id")"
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

# ---------------------------------------------------------------- main

add_elan_to_path

heading "Environment of the system '$OS'"
if [ "$HAVE_SUBSCRIPT" -eq 0 ]; then
  note "No subscript exists for this system. The check covers the universal requirements only."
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
