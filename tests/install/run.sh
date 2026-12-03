#!/bin/sh
# The tests of install.sh, for one system.
#
# These tests serve a developer, who checks with them whether a modification
# affects the installation. A user of the framework runs install.sh alone.
#
# Usage: sh tests/install/run.sh [<system>] [--keep]
#
# Every system runs the same cases, with its own bindings.
#
# 1. The cases of tests/install/framework_cases.sh hold no detail of a
#    system. Each one names a state, the faults of a run and the expected
#    facts.
# 2. The five tests of a system at the end of this file use the values of
#    the system.
#
# The system mock binds the cases to stubs of every tool, so its run tests
# the universal part of install.sh on any host, in no virtual machine. A real
# system, such as macos or linux, binds the same cases to real tasks inside
# its virtual machine. No mock runs there. A case without a real task on a
# system counts as not applicable, with its reason.
#
# The files of the mock system and of the real systems exist side by side in
# tests/install/systems. Without an argument the system is the one of this
# host, when its file exists. Otherwise it is mock. An argument selects any
# system, mock included. The file tests/install/systems/template.sh states
# the content of the file of a system. After the tests of a real system the
# script removes the tools that it installed in the virtual machine, then
# shuts the machine down. The option --keep leaves the machine running, as
# the tests left it.
#
# The variable CASES_ONLY holds a regular expression. With it, only the cases
# whose name matches run, and the five tests of a system do not run.

set -u

TESTS=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
ROOT=$(CDPATH= cd -- "$TESTS/../.." && pwd)

# The system of this host, with the names of install.sh.
case $(uname -s) in
  Darwin) HOST_SYSTEM=macos ;;
  Linux) HOST_SYSTEM=linux ;;
  MINGW*|MSYS*|CYGWIN*) HOST_SYSTEM=windows ;;
  *) HOST_SYSTEM=unknown ;;
esac

SYSTEM=
KEEP=0
for arg in "$@"; do
  case $arg in
    --keep) KEEP=1 ;;
    *) SYSTEM=$arg ;;
  esac
done
if [ -z "$SYSTEM" ]; then
  if [ -f "$TESTS/systems/$HOST_SYSTEM.sh" ]; then SYSTEM=$HOST_SYSTEM; else SYSTEM=mock; fi
fi
case $SYSTEM in
  *[!a-z0-9_]*|'') echo "run.sh: the system name '$SYSTEM' is not valid" >&2; exit 64 ;;
esac
[ -f "$TESTS/systems/$SYSTEM.sh" ] \
  || { echo "run.sh: no file tests/install/systems/$SYSTEM.sh exists" >&2; exit 64; }

TMP_BASE=${TMPDIR:-/tmp}
BASE=$(mktemp -d "${TMP_BASE%/}/install-tests.XXXXXX") || exit 1
trap 'if [ "$FAILURES" -eq 0 ]; then rm -rf "$BASE"; fi' EXIT

FAILURES=0
FAILED_CASES=0
LAST_FAILED=
CASES=0
NOT_APPLICABLE=0
OUT=/dev/null

fail() {
  FAILURES=$((FAILURES + 1))
  if [ "$LAST_FAILED" != "$CASES" ]; then
    FAILED_CASES=$((FAILED_CASES + 1))
    LAST_FAILED=$CASES
  fi
  echo "FAIL $CASE: $1"
  sed 's/^/     | /' "$OUT"
}

# Starts the case $1 in the state $2. The arguments after them are the
# features that the case needs. The function returns 1 for a case that does
# not run. Such a case is outside the selection of CASES_ONLY, or the system
# lacks one of its features.
begin() {
  CASE=$1
  if [ -n "${CASES_ONLY:-}" ] && ! printf '%s\n' "$CASE" | grep -q -E -e "$CASES_ONLY"; then
    return 1
  fi
  CASES=$((CASES + 1))
  begin_name=$1; begin_state=$2; shift 2
  for feature in "$@"; do
    if reason=$(sys_lacks "$feature"); then
      NOT_APPLICABLE=$((NOT_APPLICABLE + 1))
      echo "n/a   $CASE"
      echo "      $reason"
      return 1
    fi
  done
  harness_begin "$begin_name" "$begin_state"
}

expect_code() { [ "$CODE" -eq "$1" ] || fail "the exit code is $CODE, not $1"; }
expect_out() { grep -q -e "$1" "$OUT" || fail "the output lacks '$1'"; }
expect_no_out() { ! grep -q -e "$1" "$OUT" || fail "the output holds '$1'"; }

# Applies the check $1 to each line of the value $2, after the prefix $3.
expect_each() {
  old_ifs=$IFS
  IFS='
'
  for line in $2; do
    IFS=$old_ifs
    "$1" "$3$line"
  done
  IFS=$old_ifs
}

# ---------------------------------------------------------------- the cases

# shellcheck disable=SC1090
. "$TESTS/systems/$SYSTEM.sh"
# shellcheck disable=SC1090
. "$TESTS/$SYS_HARNESS"
. "$TESTS/framework_cases.sh"
harness_end

# ---------------------------------------------------------------- the tests of a system

if [ -n "${CASES_ONLY:-}" ]; then
  if [ "$KEEP" -eq 0 ]; then sys_end; fi
  echo "install tests on the system '$SYSTEM': $((CASES - NOT_APPLICABLE - FAILED_CASES)) passed, $NOT_APPLICABLE not applicable, $FAILED_CASES failed, of the selected cases. Logs in $BASE"
  trap - EXIT
  [ "$FAILED_CASES" -eq 0 ] || exit 1
  exit 0
fi

sys_new "a new system lacks tools"
sys_run "" --check
expect_code 1
expect_each expect_out "$SYS_MISSING" "missing  "
expect_each expect_out "$SYS_PLANS" "plan: "

if [ "$FAILURES" -eq 0 ]; then
  sys_case "the user cancels, so the script installs nothing"
  sys_run "n
"
  expect_code 2
  expect_out "Cancelled"
  sys_run "" --check
  expect_code 1
  expect_each expect_out "$SYS_MISSING" "missing  "
fi

if [ "$FAILURES" -eq 0 ]; then
  sys_case "the script installs, builds and tests"
  sys_run "" --yes
  expect_code 0
  expect_out "The package is built and its tests pass"
fi

if [ "$FAILURES" -eq 0 ]; then
  sys_case "a second run asks nothing"
  sys_run ""
  expect_code 0
  expect_no_out "missing  "
  expect_no_out "Install these tools now"
  expect_out "The package is built and its tests pass"
fi

if [ "$FAILURES" -eq 0 ]; then
  sys_case "the removal takes away what the script installed"
  sys_run "" --uninstall --yes
  expect_code 0
  sys_run "" --check
  expect_code 1
  expect_each expect_out "$SYS_MISSING" "missing  "
fi

sys_end

PASSED=$((CASES - NOT_APPLICABLE - FAILED_CASES))
if [ "$FAILURES" -eq 0 ]; then
  echo "install tests on the system '$SYSTEM': $CASES cases, $PASSED passed, $NOT_APPLICABLE not applicable"
else
  echo "install tests on the system '$SYSTEM': $CASES cases, $PASSED passed, $NOT_APPLICABLE not applicable, $FAILED_CASES failed, logs in $BASE"
  exit 1
fi
