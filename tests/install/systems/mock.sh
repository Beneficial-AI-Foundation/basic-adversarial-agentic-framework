# The mock system, for tests/install/run.sh. It runs install.sh with the mock
# subscripts of tests/install/os, with the mock provider of tests/install/vm
# and with stubs of every tool. The PATH of a case holds the stubs and a few
# basic utilities.

ALL="git elan cc libcurl python3 openssl"
UTILITIES="sh cat grep sed head tail sort tr mkdir rm chmod mktemp uname tee dirname tar cp"

# A new mock system holds git and cc alone.
SYS_MISSING="elan, with lake and lean on the PATH
libcurl 7.85.0 or later with TLS support, its headers and curl-config
python3 with the ssl module
openssl"

SYS_PLANS="create a stub of elan
create a stub of libcurl
create a stub of python3
create a stub of openssl"

# Starts a case. It creates an empty mock system with the stubs of $2.
begin() {
  CASE=$1
  CASES=$((CASES + 1))
  W=$BASE/$CASES
  MOCK_BIN=$W/bin; MOCK_STATE=$W/state; UTILS=$W/utils
  OUT=$W/out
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
    sh "$ROOT/install.sh" $ARGS > "$OUT" 2>&1
  CODE=$?
}

expect_line() { grep -q -x -e "$2" "$MOCK_STATE/$1" 2> /dev/null || fail "the file $1 lacks the line '$2'"; }
expect_no_line() { ! grep -q -e "$2" "$MOCK_STATE/$1" 2> /dev/null || fail "the file $1 holds '$2'"; }
expect_calls() { [ "$(cat "$MOCK_STATE/$1" 2> /dev/null | tr '\n' ',')" = "$2" ] \
  || fail "the calls of $1 are '$(cat "$MOCK_STATE/$1" 2> /dev/null | tr '\n' ',')', not '$2'"; }

sys_new() {
  begin "$1" "git cc"
}

sys_case() {
  CASE=$1
  CASES=$((CASES + 1))
}

sys_run() {
  INPUT=$1; shift
  ARGS="$*"
  run
}

sys_end() {
  :
}

sys_framework_cases() {
  . "$TESTS/framework_cases.sh"
}
