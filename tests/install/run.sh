#!/bin/sh
# The tests of install.sh. They run the script with the mock subscripts of
# tests/install/os and with stubs of every tool, so they install nothing and
# build nothing. The PATH of a case holds the stubs and a few basic utilities.
#
# Usage: sh tests/install/run.sh

set -u

TESTS=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
ROOT=$(CDPATH= cd -- "$TESTS/../.." && pwd)
ALL="git elan cc libcurl python3 openssl"
UTILITIES="sh cat grep sed head tail sort tr mkdir rm chmod mktemp uname tee dirname tar cp"

BASE=$(mktemp -d "${TMPDIR:-/tmp}/install-tests.XXXXXX") || exit 1
trap 'rm -rf "$BASE"' EXIT

FAILURES=0
CASES=0

# Starts a case. It creates an empty mock system with the stubs of $2.
begin() {
  CASE=$1
  CASES=$((CASES + 1))
  W=$BASE/$CASES
  MOCK_BIN=$W/bin; MOCK_STATE=$W/state; UTILS=$W/utils
  mkdir -p "$MOCK_BIN" "$MOCK_STATE" "$UTILS" "$W/home" "$W/tmp"
  for u in $UTILITIES; do ln -s "$(command -v "$u")" "$UTILS/$u"; done
  . "$TESTS/stubs.sh"
  for id in $2; do mock_stub "$id"; done
  OS_NAME=mock; OS_SCRIPTS=$TESTS/os; INPUT=; ARGS=
}

# Runs install.sh. The arguments are further variables of the environment.
run() {
  # shellcheck disable=SC2086
  printf '%s' "$INPUT" | env -i PATH="$MOCK_BIN:$UTILS" HOME="$W/home" TMPDIR="$W/tmp" \
    INSTALL_OS="$OS_NAME" INSTALL_OS_DIR="$OS_SCRIPTS" MOCK_TESTS="$TESTS" \
    INSTALL_VM=mock INSTALL_VM_DIR="$TESTS/vm" \
    MOCK_BIN="$MOCK_BIN" MOCK_STATE="$MOCK_STATE" "$@" \
    sh "$ROOT/install.sh" $ARGS > "$W/out" 2>&1
  CODE=$?
}

fail() {
  FAILURES=$((FAILURES + 1))
  echo "FAIL $CASE: $1"
  sed 's/^/     | /' "$W/out"
}

expect_code() { [ "$CODE" -eq "$1" ] || fail "the exit code is $CODE, not $1"; }
expect_out() { grep -q -e "$1" "$W/out" || fail "the output lacks '$1'"; }
expect_no_out() { ! grep -q -e "$1" "$W/out" || fail "the output holds '$1'"; }
expect_line() { grep -q -x -e "$2" "$MOCK_STATE/$1" 2> /dev/null || fail "the file $1 lacks the line '$2'"; }
expect_no_line() { ! grep -q -e "$2" "$MOCK_STATE/$1" 2> /dev/null || fail "the file $1 holds '$2'"; }
expect_calls() { [ "$(cat "$MOCK_STATE/$1" 2> /dev/null | tr '\n' ',')" = "$2" ] \
  || fail "the calls of $1 are '$(cat "$MOCK_STATE/$1" 2> /dev/null | tr '\n' ',')', not '$2'"; }

LAKE_OK="lake build prove scenarios,lake test,"

begin "a ready environment builds and tests without a question" "$ALL"
run
expect_code 0
expect_no_out "Install these tools now"
expect_out "The package is built and its tests pass"
expect_calls lake.calls "$LAKE_OK"

begin "missing tools, answer yes" "git cc"
INPUT="y
"
run
expect_code 0
expect_out "missing  elan"
expect_out "plan: create a stub of libcurl"
expect_out "Install these tools now"
expect_calls install.calls "os_install elan,os_install libcurl,os_install python3,os_install openssl,"
expect_calls lake.calls "$LAKE_OK"

begin "missing tools, answer no" "git cc"
INPUT="n
"
run
expect_code 2
expect_out "Cancelled"
expect_calls install.calls ""
expect_calls lake.calls ""

begin "missing tools, no answer" "git cc"
run
expect_code 2
expect_calls lake.calls ""

begin "missing tools, option --yes" ""
ARGS=--yes
run
expect_code 0
expect_no_out "Install these tools now"
expect_calls lake.calls "$LAKE_OK"

begin "an installation fails" "git"
ARGS=--yes
run MOCK_INSTALL_FAIL="libcurl openssl"
expect_code 1
expect_out "the installation of libcurl reported a failure"
expect_out "The environment is still not ready"
expect_calls lake.calls ""

begin "option --check on a ready environment" "$ALL"
ARGS=--check
run
expect_code 0
expect_out "The environment is ready"
expect_calls lake.calls ""

begin "option --check with a missing tool" "git elan cc libcurl python3"
ARGS=--check
run
expect_code 1
expect_out "missing  openssl"
expect_no_out "Install these tools now"
expect_calls install.calls ""

begin "a libcurl below 7.85.0" "$ALL"
ARGS=--check
run MOCK_CURL_VERNUM=075100
expect_code 1
expect_out "libcurl has the version number 075100, below 075500"

begin "a libcurl without TLS support" "$ALL"
ARGS=--check
run MOCK_CURL_NOTLS=1
expect_code 1
expect_out "a libcurl without TLS support"

begin "a further requirement of the system" "$ALL"
INPUT="y
"
run MOCK_EXTRA_REQUIREMENTS=mock_sdk
expect_code 0
expect_out "missing  the SDK of the mock system"
expect_calls install.calls "os_install mock_sdk,"
expect_calls lake.calls "$LAKE_OK"

begin "the build fails at the link step" "$ALL"
run MOCK_BUILD=curl
expect_code 3
expect_out "Build report"
expect_out "Targets  prove:exe scenarios:exe"
expect_out "The linker did not find the library libcurl"
expect_out "Action\\. Install the development files of libcurl"
expect_out "Full log"
expect_calls lake.calls "lake build prove scenarios,"

begin "the build fails with an invalid configuration" "$ALL"
run MOCK_BUILD=config
expect_code 3
expect_out "The compiled configuration of Lake is invalid"
expect_out "lake -R build prove scenarios"

begin "the build fails with a cause of the system" "$ALL"
run MOCK_BUILD=os
expect_code 3
expect_out "The mock system refused the build"
expect_no_out "No known cause"

begin "the build fails with an unknown cause" "$ALL"
run MOCK_BUILD=unknown
expect_code 3
expect_out "with the exit code 7"
expect_out "No known cause matches the log"
expect_calls lake.calls "lake build prove scenarios,"

begin "the tests fail" "$ALL"
run MOCK_TEST=fail
expect_code 4
expect_out "Test report"
expect_out "FAIL book hk_art_40"
expect_calls lake.calls "$LAKE_OK"

begin "a system without a subscript, ready" "$ALL"
OS_NAME=nosuchsystem
run
expect_code 0
expect_out "No subscript exists for this system"
expect_calls lake.calls "$LAKE_OK"

begin "a system without a subscript, with a missing tool" "git"
OS_NAME=nosuchsystem
ARGS=--yes
run
expect_code 1
expect_out "this script cannot install a tool here"
expect_calls lake.calls ""

begin "a subscript that installs nothing" "$ALL"
OS_NAME=mock_checkonly
ARGS=--yes
run
expect_code 1
expect_out "missing  the SDK of the mock system"
expect_out "installs no tool"
expect_calls lake.calls ""

begin "an unknown option" "$ALL"
ARGS=--frobnicate
run
expect_code 64
expect_calls lake.calls ""

begin "the option --os selects the system" "$ALL"
OS_NAME=nosuchsystem
ARGS="--os mock_checkonly --check"
run
expect_code 1
expect_out "Environment of the system 'mock_checkonly'"

# The cases of the option --vm, with the mock provider of tests/install/vm.
VM=adversarial-install-mock

begin "a virtual machine runs the script" "$ALL"
ARGS=--vm
run
expect_code 0
expect_out "image    image-of-the-mock-system"
expect_out "The package is built and its tests pass"
expect_out "ended with the exit code 0"
expect_line vm.calls "create $VM image-of-the-mock-system"
expect_line vm.calls "put $VM adversarial-source.tar"
expect_line vm.calls "run $VM cd adversarial && sh install.sh --os mock"
expect_no_line vm.calls "delete"
expect_out "ok       the mock provider"
expect_out "size     none"
expect_calls lake.calls "$LAKE_OK"
[ -f "$MOCK_STATE/vm/$VM/adversarial/install.sh" ] || fail "the virtual machine lacks the source"
[ ! -e "$MOCK_STATE/vm/$VM/adversarial/.lake" ] || fail "the virtual machine holds the directory .lake"

begin "a virtual machine, deleted at the end" "$ALL"
ARGS="--vm --vm-delete"
run
expect_code 0
expect_line vm.calls "delete $VM"
expect_out "is deleted"

begin "a virtual machine with missing tools, answer yes" "git cc"
ARGS=--vm
INPUT="y
"
run
expect_code 0
expect_out "Install these tools now"
expect_calls install.calls "os_install elan,os_install libcurl,os_install python3,os_install openssl,"

begin "a virtual machine passes the options --check and --yes on" "git"
ARGS="--vm --check --yes"
run
expect_code 1
expect_line vm.calls "run $VM cd adversarial && sh install.sh --os mock --check --yes"
expect_calls lake.calls ""

begin "a virtual machine returns the exit code of a failed build" "$ALL"
ARGS=--vm
run MOCK_BUILD=curl
expect_code 3
expect_out "Build report"
expect_out "ended with the exit code 3"

begin "an existing virtual machine, reused" "$ALL"
ARGS=--vm
run
ARGS="--vm --vm-reuse"
run
expect_code 0
expect_out "The virtual machine exists, so this run uses it"
[ "$(grep -c '^create ' "$MOCK_STATE/vm.calls")" -eq 1 ] || fail "the provider created the machine again"

begin "the option --vm-reuse without a machine creates one" "$ALL"
ARGS="--vm --vm-reuse"
run
expect_code 0
expect_line vm.calls "create $VM image-of-the-mock-system"

begin "a provider that is not ready, installed by the host" "$ALL"
ARGS="--vm --yes"
run MOCK_VM_UNAVAILABLE=1
expect_code 0
expect_out "missing  the mock provider"
expect_out "plan: create a stub of mock"
expect_calls install.calls "os_install mock,"
expect_line vm.calls "create $VM image-of-the-mock-system"
expect_calls lake.calls "$LAKE_OK"

begin "a provider that is not ready, answer no" "$ALL"
ARGS=--vm
INPUT="n
"
run MOCK_VM_UNAVAILABLE=1
expect_code 2
expect_out "created no virtual machine"
expect_calls install.calls ""
expect_no_line vm.calls "create"

begin "a provider that is not ready, with the option --check" "$ALL"
ARGS="--vm --check"
run MOCK_VM_UNAVAILABLE=1
expect_code 1
expect_calls install.calls ""
expect_no_line vm.calls "create"

begin "a provider whose installation fails" "$ALL"
ARGS="--vm --yes"
run MOCK_VM_UNAVAILABLE=1 MOCK_INSTALL_FAIL=mock
expect_code 1
expect_out "The provider 'mock' is still not ready"
expect_no_line vm.calls "create"

begin "a provider that is not ready, on a host that installs nothing" "$ALL"
OS_NAME=mock_checkonly
ARGS="--vm --os mock --yes"
run MOCK_VM_UNAVAILABLE=1
expect_code 1
expect_out "has no subscript that installs the provider"
expect_no_line vm.calls "create"

begin "a virtual machine of a system other than the host" "$ALL"
OS_NAME=mock_checkonly
ARGS="--vm --os mock"
run
expect_code 0
expect_out "Virtual machine of the system 'mock'"
expect_out "Test environment of the host 'mock_checkonly'"
expect_line vm.calls "run $VM cd adversarial && sh install.sh --os mock"
expect_calls lake.calls "$LAKE_OK"

begin "a provider that fails to create the machine" "$ALL"
ARGS=--vm
run MOCK_VM_CREATE_FAIL=1
expect_code 1
expect_out "could not create the virtual machine"
expect_calls lake.calls ""

begin "an unknown provider" "$ALL"
ARGS=--vm
run INSTALL_VM=nosuchprovider
expect_code 1
expect_out "No provider of virtual machines has the name 'nosuchprovider'"

begin "a system whose subscript states no virtual machine" "$ALL"
OS_NAME=mock_checkonly
ARGS=--vm
run
expect_code 1
expect_out "states no virtual machine for the provider 'mock'"

begin "a system whose subscript knows another provider only" "$ALL"
ARGS=--vm
mkdir -p "$W/vm"; cp "$TESTS/vm/mock.sh" "$W/vm/other.sh"
run INSTALL_VM=other INSTALL_VM_DIR="$W/vm"
expect_code 1
expect_out "states no virtual machine for the provider 'other'"

# The cases of the subscripts of the real systems. A file cases_<name>.sh sets
# OS_NAME to its system and OS_SCRIPTS to "$ROOT/install/os" after each begin.
for cases in "$TESTS"/cases_*.sh; do
  # shellcheck disable=SC1090
  [ -f "$cases" ] && . "$cases"
done

if [ "$FAILURES" -eq 0 ]; then
  echo "install tests: $CASES cases passed"
else
  echo "install tests: $FAILURES failed checks in $CASES cases"
  exit 1
fi
