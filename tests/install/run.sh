#!/bin/sh
# The tests of install.sh, for one system.
#
# Usage: sh tests/install/run.sh [<system>] [--keep]
#
# The system is mock by default. Its file tests/install/systems/<system>.sh
# states the values of that system and the way to run install.sh on it. The
# file tests/install/systems/template.sh states both.
#
# The four cases below are the same for every system. With the system mock
# they use stubs of every tool, so they install nothing and build nothing.
# With a real system they run inside the virtual machine of that system, and
# the values of the mock system give way to the values of the real one. The
# option --keep leaves that virtual machine in place at the end.
#
# The mock system adds the cases of tests/install/framework_cases.sh, which
# need a tool, an installation, a build or a provider that fails on request.

set -u

TESTS=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
ROOT=$(CDPATH= cd -- "$TESTS/../.." && pwd)

SYSTEM=mock
KEEP=0
for arg in "$@"; do
  case $arg in
    --keep) KEEP=1 ;;
    *) SYSTEM=$arg ;;
  esac
done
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

# shellcheck disable=SC1090
. "$TESTS/systems/$SYSTEM.sh"

# ---------------------------------------------------------------- the cases of every system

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

sys_end

# ---------------------------------------------------------------- the cases of the framework

if command -v sys_framework_cases > /dev/null 2>&1; then sys_framework_cases; fi

if [ "$FAILURES" -eq 0 ]; then
  echo "install tests on the system '$SYSTEM': $CASES cases passed"
else
  echo "install tests on the system '$SYSTEM': $FAILURES failed checks in $CASES cases, logs in $BASE"
  exit 1
fi
