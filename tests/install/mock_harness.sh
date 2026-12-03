# The mock bindings of the cases, for tests/install/run.sh. They run
# install.sh with the mock OS dependent installation scripts of
# tests/install/os, with the mock provider of tests/install/vm and with stubs
# of every tool. The PATH of a case holds the stubs and a few basic utilities.
# A state of the system is a set of stubs. A fault is a variable that a stub
# or a mock script reads. An expected fact is a line in a log of the stubs.

ALL="git elan cc libcurl python3 openssl"
UTILITIES="sh cat grep sed head tail sort tr mkdir rm chmod mktemp uname tee dirname tar cp"
LAKE_OK="lake build prove scenarios,lake test,"
VM=adversarial-install-mock

# Prints the stubs of the state $1.
mock_state() {
  case $1 in
    ready) echo "$ALL" ;;
    new) echo "$SYS_NEW" ;;
    bare) echo "" ;;
    but_one) echo "git elan cc libcurl python3" ;;
  esac
}

# Starts a case. It creates an empty mock system with the stubs of the state.
harness_begin() {
  W=$BASE/$CASES
  MOCK_BIN=$W/bin; MOCK_STATE=$W/state; UTILS=$W/utils
  OUT=$W/out
  mkdir -p "$MOCK_BIN" "$MOCK_STATE" "$UTILS" "$W/home" "$W/tmp"
  for u in $UTILITIES; do ln -s "$(command -v "$u")" "$UTILS/$u"; done
  . "$TESTS/stubs.sh"
  for id in $(mock_state "$2"); do mock_stub "$id"; done
  OS_NAME=mock; OS_SCRIPTS=$TESTS/os; INPUT=; ARGS=
}

# Prints the variables of the fault $1.
mock_fault() {
  case $1 in
    install_fail) echo "MOCK_INSTALL_FAIL=$SYS_FAIL" ;;
    uninstall_fail) echo "MOCK_UNINSTALL_FAIL=$SYS_FAIL" ;;
    curl_old) echo "MOCK_CURL_VERNUM=075100" ;;
    curl_notls) echo "MOCK_CURL_NOTLS=1" ;;
    extra_requirement) echo "MOCK_EXTRA_REQUIREMENTS=$SYS_EXTRA_ID" ;;
    build_link|build_any) echo "MOCK_BUILD=curl" ;;
    build_config) echo "MOCK_BUILD=config" ;;
    build_os) echo "MOCK_BUILD=os" ;;
    build_unknown) echo "MOCK_BUILD=unknown" ;;
    test_fail) echo "MOCK_TEST=fail" ;;
    vm_unavailable) echo "MOCK_VM_UNAVAILABLE=1" ;;
    vm_create_fail) echo "MOCK_VM_CREATE_FAIL=1" ;;
    vm_stop_fail) echo "MOCK_VM_STOP_FAIL=1" ;;
    provider_install_fail) echo "MOCK_INSTALL_FAIL=$SYS_PROVIDER" ;;
    unknown_provider) echo "INSTALL_VM=nosuchprovider" ;;
    other_provider)
      mkdir -p "$W/vm"; cp "$TESTS/vm/mock.sh" "$W/vm/other.sh"
      echo "INSTALL_VM=other INSTALL_VM_DIR=$W/vm" ;;
  esac
}

# Runs install.sh. The arguments are the faults of the run.
run() {
  faults=
  for fault in "$@"; do faults="$faults $(mock_fault "$fault")"; done
  # shellcheck disable=SC2086
  printf '%s' "$INPUT" | env -i PATH="$MOCK_BIN:$UTILS" HOME="$W/home" TMPDIR="$W/tmp" \
    INSTALL_OS="$OS_NAME" INSTALL_OS_DIR="$OS_SCRIPTS" MOCK_TESTS="$TESTS" \
    INSTALL_VM=mock INSTALL_VM_DIR="$TESTS/vm" \
    MOCK_BIN="$MOCK_BIN" MOCK_STATE="$MOCK_STATE" $faults \
    sh "$ROOT/install.sh" $ARGS > "$OUT" 2>&1
  CODE=$?
}

expect_line() { grep -q -x -e "$2" "$MOCK_STATE/$1" 2> /dev/null || fail "the file $1 lacks the line '$2'"; }
expect_no_line() { ! grep -q -e "$2" "$MOCK_STATE/$1" 2> /dev/null || fail "the file $1 holds '$2'"; }
expect_calls() { [ "$(cat "$MOCK_STATE/$1" 2> /dev/null | tr '\n' ',')" = "$2" ] \
  || fail "the calls of $1 are '$(cat "$MOCK_STATE/$1" 2> /dev/null | tr '\n' ',')', not '$2'"; }

# Prints the calls of $1 for the requirements after it.
mock_calls() {
  call=$1; shift
  for id in "$@"; do printf '%s %s,' "$call" "$id"; done
}

expect_build() {
  case $1 in
    both) expect_calls lake.calls "$LAKE_OK" ;;
    only) expect_calls lake.calls "lake build prove scenarios," ;;
    none) expect_calls lake.calls "" ;;
  esac
}

expect_installed() {
  case $1 in
    # shellcheck disable=SC2086
    missing) expect_calls install.calls "$(mock_calls os_install $SYS_MISSING_IDS)" ;;
    none) expect_calls install.calls "" ;;
    *) expect_calls install.calls "os_install $1," ;;
  esac
}

# The script removes the tools in the sorted order of the record.
expect_removed() {
  case $1 in
    # shellcheck disable=SC2046
    missing) expect_calls uninstall.calls "$(mock_calls os_uninstall $(printf '%s\n' $SYS_MISSING_IDS | sort))" ;;
    none) expect_calls uninstall.calls "" ;;
  esac
}

# The file of the stub of the requirement $1.
mock_stub_file() {
  case $1 in
    libcurl) echo "$MOCK_BIN/curl-config" ;;
    *) echo "$MOCK_BIN/$1" ;;
  esac
}

expect_state() {
  for id in $ALL; do
    case " $(mock_state "$1") " in
      *" $id "*) [ -x "$(mock_stub_file "$id")" ] || fail "the tool $id is absent" ;;
      *) [ ! -e "$(mock_stub_file "$id")" ] || fail "the tool $id is present" ;;
    esac
  done
}

expect_record() {
  case $1 in
    none) [ ! -e "$W/home/.adversarial-install" ] || fail "the record of the installed tools remains" ;;
    *) [ "$(cat "$W/home/.adversarial-install" 2> /dev/null)" = "$1" ] || fail "the record does not hold '$1' alone" ;;
  esac
}

expect_vm() {
  case $1 in
    created) expect_line vm.calls "create $VM $SYS_IMAGE" ;;
    not_created) expect_no_line vm.calls "create" ;;
    deleted) expect_line vm.calls "delete $VM" ;;
    kept) expect_no_line vm.calls "delete" ;;
    stopped) expect_line vm.calls "stop $VM" ;;
    started) expect_line vm.calls "start $VM" ;;
    ran) expect_line vm.calls "run $VM cd adversarial && sh install.sh --os mock" ;;
    ran_check) expect_line vm.calls "run $VM cd adversarial && sh install.sh --os mock --check --yes" ;;
    uninstall_ran) expect_line vm.calls "run $VM cd adversarial && sh install.sh --os mock --uninstall --yes" ;;
    source)
      expect_line vm.calls "put $VM adversarial-source.tar"
      [ -f "$MOCK_STATE/vm/$VM/adversarial/install.sh" ] || fail "the virtual machine lacks the source"
      [ ! -e "$MOCK_STATE/vm/$VM/adversarial/.lake" ] || fail "the virtual machine holds the directory .lake" ;;
    created_once)
      [ "$(grep -c '^create ' "$MOCK_STATE/vm.calls")" -eq 1 ] || fail "the provider created the machine again" ;;
  esac
}

harness_end() {
  :
}
