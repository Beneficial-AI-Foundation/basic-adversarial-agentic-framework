#!/bin/sh
# The tests of install.sh, for one system.
#
# Usage: sh tests/install/run.sh [<system>] [--keep]
#
# The suite has two parts, which every run executes.
#
# 1. The tests of the universal part, in tests/install/framework_cases.sh.
#    They hold no detail of a real system, so they use the mock harness on
#    every host.
# 2. The tests of a system, which are the five cases at the end of this file.
#    In the universal framework the mock system stands for a real one, with
#    stubs of every tool. A real system replaces the mock. Its cases are true
#    tests, inside the virtual machine of that system, with the values of
#    that system.
#
# The files of the mock system and of the real systems exist side by side in
# tests/install/systems. Without an argument the system of part 2 is the one
# of this host, when its file exists. Otherwise it is mock. An argument
# selects any system, mock included. The file
# tests/install/systems/template.sh states the content of the file of a
# system. After the tests of a real system the script removes the tools that
# it installed in the virtual machine, then shuts the machine down. The
# option --keep leaves the machine running, as the tests left it.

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
CASES=0
OUT=/dev/null

fail() {
  FAILURES=$((FAILURES + 1))
  echo "FAIL $CASE: $1"
  sed 's/^/     | /' "$OUT"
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

# ---------------------------------------------------------------- the tests of the universal part

. "$TESTS/mock_harness.sh"
. "$TESTS/framework_cases.sh"

# ---------------------------------------------------------------- the tests of a system

# shellcheck disable=SC1090
. "$TESTS/systems/$SYSTEM.sh"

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

if [ "$FAILURES" -eq 0 ]; then
  echo "install tests on the system '$SYSTEM': $CASES cases passed"
else
  echo "install tests on the system '$SYSTEM': $FAILURES failed checks in $CASES cases, logs in $BASE"
  exit 1
fi
