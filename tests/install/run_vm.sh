#!/bin/sh
# The test of install.sh on a real system, inside the virtual machine that the
# subscript of the system states. The test changes nothing on the host apart
# from the virtual machine itself.
#
# The test has three cases, on one machine.
#   1. A new machine. The check must report unmet requirements, so that the
#      next case shows a real installation.
#   2. The installation, the build and the tests, without a question.
#   3. A second run. The environment is ready, so the script asks nothing.
#
# Usage: sh tests/install/run_vm.sh <system> [--keep]
#
# The variable INSTALL_VM selects the provider, which is lima by default. The
# option --keep leaves the virtual machine in place at the end.

set -u

TESTS=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
ROOT=$(CDPATH= cd -- "$TESTS/../.." && pwd)

[ $# -ge 1 ] || { echo "Usage: sh tests/install/run_vm.sh <system> [--keep]" >&2; exit 64; }
SYSTEM=$1
KEEP=0
[ "${2:-}" = --keep ] && KEEP=1

TMP_BASE=${TMPDIR:-/tmp}
LOGS=$(mktemp -d "${TMP_BASE%/}/install-vm-tests.XXXXXX") || exit 1
FAILURES=0

# Runs install.sh with the arguments after the name $1 of the case. The
# standard input is empty.
run() {
  CASE=$1; shift
  LOG=$LOGS/$(printf '%s' "$CASE" | tr ' ' '-').log
  echo "case: $CASE"
  sh "$ROOT/install.sh" --vm --os "$SYSTEM" "$@" < /dev/null > "$LOG" 2>&1
  CODE=$?
  echo "      exit code $CODE, log $LOG"
}

fail() {
  FAILURES=$((FAILURES + 1))
  echo "FAIL $CASE: $1"
}

expect_code() { [ "$CODE" -eq "$1" ] || fail "the exit code is $CODE, not $1"; }
expect_out() { grep -q -e "$1" "$LOG" || fail "the output lacks '$1'"; }
expect_no_out() { ! grep -q -e "$1" "$LOG" || fail "the output holds '$1'"; }

run "a new machine lacks tools" --check
expect_code 1
expect_out "missing  "
expect_out "Missing tools"

if [ "$FAILURES" -eq 0 ]; then
  run "the script installs, builds and tests" --vm-reuse --yes
  expect_code 0
  expect_out "The package is built and its tests pass"
fi

if [ "$FAILURES" -eq 0 ]; then
  if [ "$KEEP" -eq 1 ]; then
    run "a second run asks nothing" --vm-reuse
  else
    run "a second run asks nothing" --vm-reuse --vm-delete
  fi
  expect_code 0
  expect_no_out "missing  "
  expect_no_out "Install these tools now"
  expect_out "The package is built and its tests pass"
fi

if [ "$FAILURES" -eq 0 ]; then
  echo "install tests on the system '$SYSTEM': 3 cases passed"
else
  echo "install tests on the system '$SYSTEM': $FAILURES failed checks, logs in $LOGS"
  echo "The virtual machine remains for an inspection."
  exit 1
fi
