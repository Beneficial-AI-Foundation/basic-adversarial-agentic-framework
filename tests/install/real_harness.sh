# The real bindings of the cases, for tests/install/run.sh. They run
# install.sh on a real system, inside the virtual machine that the OS
# dependent installation script of the system states. No stub and no mock
# take part.
#
# A state of the system is a real state of the virtual machine. A fault is a
# real fault. The file tests/install/systems/<name>_guest.sh holds the tasks
# of the system for both, and it runs inside the machine. An expected fact is
# a fact of the machine, or a text of the output of install.sh.
#
# A case without the option --vm runs install.sh inside the machine, in a
# copy of the source that keeps its build between the cases. A case with the
# option --vm runs install.sh on the host, from a copy of the source. Such a
# case differs from its mock binding in two points. A new real machine lacks
# tools, so a case in the state ready passes the option --yes. Such a case
# uses the machine of the previous case when one exists, unless it sets
# VM_FRESH.
#
# The provider is Lima. The harness reads the machine through limactl.

ALL="git elan cc libcurl python3 openssl"
VM=adversarial-install-$SYS_NAME
SOURCE=$BASE/source
GUEST_TREE=adversarial-tests
GUEST_TASKS="sh tests/install/systems/${SYS_NAME}_guest.sh"
GUEST_LOG=$BASE/guest.log
GUEST_READY=0
RUNS=0

# Copies the source of the package to the directory $SOURCE of the host.
real_source() {
  [ -d "$SOURCE" ] && return 0
  mkdir -p "$SOURCE"
  (cd "$ROOT" && git ls-files -co --exclude-standard) | while IFS= read -r f; do
    [ -e "$ROOT/$f" ] && printf '%s\n' "$f"
  done > "$BASE/source.list"
  tar --no-xattrs -cf - -C "$ROOT" -T "$BASE/source.list" | tar -xf - -C "$SOURCE"
}

vm_present() { limactl list -q 2> /dev/null | grep -qx "$VM"; }
vm_status() { limactl list --format '{{.Status}}' "$VM" 2> /dev/null; }
vm_remove() { limactl delete --force "$VM" > /dev/null 2>&1; }
vm_up() {
  [ "$(vm_status)" = Running ] || limactl start --tty=false "$VM" > /dev/null 2>&1
}

# Runs the command $1 inside the machine, in the home directory.
guest() {
  limactl shell --workdir / "$VM" sh -c "cd && $1"
}

# Runs the task $1 of the system, in the directory $2 of the machine.
guest_task() {
  guest "cd ${2:-$GUEST_TREE} && $GUEST_TASKS $1"
}

# Prepares the machine for the cases that run inside it. The machine holds no
# tool of an earlier run, and the directory $GUEST_TREE holds the source.
guest_init() {
  [ "$GUEST_READY" -eq 1 ] && return 0
  real_source
  echo "      preparation of the virtual machine"
  sh "$SOURCE/install.sh" --vm --os "$SYS_NAME" --vm-reuse --uninstall --yes > "$BASE/prepare.log" 2>&1
  guest "mkdir -p $GUEST_TREE && tar -xf adversarial-source.tar -C $GUEST_TREE" >> "$BASE/prepare.log" 2>&1 || return 1
  guest_task init >> "$BASE/prepare.log" 2>&1 || return 1
  GUEST_READY=1
}

harness_begin() {
  echo "case  $1"
  STATE=$2
  OS_NAME=; INPUT=; ARGS=
  VM_FRESH=0
  CASE_RUNS=0
  VM_IDS=
  PLACE=guest
  OUT=$BASE/case-$CASES.out
  : > "$OUT"
}

# Runs install.sh. The arguments are the faults of the run.
run() {
  CASE_RUNS=$((CASE_RUNS + 1))
  RUNS=$((RUNS + 1))
  OUT=$BASE/run-$RUNS.out
  case " $ARGS " in
    *" --vm "*) PLACE=host; run_host "$@" ;;
    *) PLACE=guest; run_guest "$@" ;;
  esac
  echo "      exit code $CODE of install.sh $ARGS"
}

run_guest() {
  CODE=99
  guest_init || { echo "the preparation of the virtual machine failed" > "$OUT"; return; }
  if [ "$CASE_RUNS" -eq 1 ]; then
    guest_task "state $STATE" >> "$GUEST_LOG" 2>&1 \
      || { echo "the system did not reach the state $STATE" > "$OUT"; return; }
  fi
  for fault in "$@"; do
    guest_task "fault $fault" >> "$GUEST_LOG" 2>&1 \
      || { echo "the fault $fault did not take place" > "$OUT"; return; }
  done
  variables=
  [ -z "$OS_NAME" ] || variables="INSTALL_OS=$OS_NAME "
  printf '%s' "$INPUT" | guest "cd $GUEST_TREE && ${variables}sh install.sh $ARGS" > "$OUT" 2>&1
  CODE=$?
  if [ $# -gt 0 ]; then guest_task repair >> "$GUEST_LOG" 2>&1; fi
}

run_host() {
  real_source
  GUEST_READY=0
  arguments=$ARGS
  case " $arguments " in *" --os "*) ;; *) arguments="$arguments --os $SYS_NAME" ;; esac
  if [ "$CASE_RUNS" -eq 1 ]; then
    case $STATE in
      ready) [ "$VM_FRESH" -eq 0 ] || vm_remove ;;
      *) vm_remove ;;
    esac
  fi
  if [ "$STATE" = ready ]; then
    case " $arguments " in *" --yes "*|*" --check "*) ;; *) arguments="$arguments --yes" ;; esac
    if [ "$VM_FRESH" -eq 0 ]; then
      case " $arguments " in *" --vm-reuse "*) ;; *) arguments="$arguments --vm-reuse" ;; esac
    fi
  fi
  variables=
  for fault in "$@"; do
    case $fault in
      # The provider rejects the size of the disk.
      vm_create_fail) variables="$variables LIMA_DISK=x" ;;
      unknown_provider) variables="$variables INSTALL_VM=nosuchprovider" ;;
      # A source file holds a line that is not Lean.
      build_any) printf '\nthis line is not Lean\n' >> "$SOURCE/Adversarial/Agent.lean" ;;
      *) echo "no real task exists for the fault $fault" > "$OUT"; CODE=99; return ;;
    esac
  done
  # shellcheck disable=SC2086
  printf '%s' "$INPUT" | env $variables sh "$SOURCE/install.sh" $arguments > "$OUT" 2>&1
  CODE=$?
  for fault in "$@"; do
    case $fault in
      build_any) cp "$ROOT/Adversarial/Agent.lean" "$SOURCE/Adversarial/Agent.lean" ;;
    esac
  done
  if [ "$(vm_status)" = Running ]; then
    VM_IDS="$VM_IDS $(guest 'cat /etc/machine-id' 2> /dev/null)"
  fi
}

# The headings of install.sh tell which stages ran.
expect_build() {
  case $1 in
    both)
      grep -q -x -e "== Build ==" "$OUT" || fail "the build did not run"
      grep -q -x -e "== Tests ==" "$OUT" || fail "the tests did not run" ;;
    only)
      grep -q -x -e "== Build ==" "$OUT" || fail "the build did not run"
      ! grep -q -x -e "== Tests ==" "$OUT" || fail "the tests ran" ;;
    none)
      ! grep -q -x -e "== Build ==" "$OUT" || fail "the build ran"
      ! grep -q -x -e "== Tests ==" "$OUT" || fail "the tests ran" ;;
  esac
}

# Counts the lines of $OUT that start with the text $1.
count_lines() {
  grep -c -e "^  $1 " "$OUT"
}

expect_installed() {
  case $1 in
    missing)
      expect_each expect_out "$SYS_MISSING" "  installing "
      [ "$(count_lines installing)" -eq "$(printf '%s\n' "$SYS_MISSING" | grep -c .)" ] \
        || fail "the script installed another number of tools" ;;
    none) [ "$(count_lines installing)" -eq 0 ] || fail "the script installed a tool" ;;
    *) fail "no real check exists for the installation of $1" ;;
  esac
}

# With the option --vm-reset the script hides the output of the removal, so
# its statement on the result stands for the lines of the removal. The case
# then verifies the state of the machine.
expect_removed() {
  case $1 in
    missing)
      if grep -q -e "holds no tool of the script any more" "$OUT"; then return 0; fi
      expect_each expect_out "$SYS_MISSING" "  removing "
      [ "$(count_lines removing)" -eq "$(printf '%s\n' "$SYS_MISSING" | grep -c .)" ] \
        || fail "the script removed another number of tools" ;;
    none) [ "$(count_lines removing)" -eq 0 ] || fail "the script removed a tool" ;;
  esac
}

# The tools of the machine, as the task probe of the system reports them.
expect_state() {
  vm_up
  present=$(limactl shell --workdir / "$VM" sh -s probe < "$TESTS/systems/${SYS_NAME}_guest.sh" 2> /dev/null)
  case $1 in
    ready) wanted=$ALL ;;
    *) wanted=$SYS_NEW ;;
  esac
  [ "$present" = "$wanted" ] || fail "the system holds '$present', not '$wanted'"
}

expect_record() {
  vm_up
  record=$(guest "cat .adversarial-install 2> /dev/null | tr '\n' ' '" 2> /dev/null)
  record=${record% }
  case $1 in
    none) [ -z "$record" ] || fail "the record of the installed tools holds '$record'" ;;
    *) [ "$record" = "$1" ] || fail "the record holds '$record', not '$1' alone" ;;
  esac
}

expect_vm() {
  case $1 in
    created|kept) vm_present || fail "the virtual machine does not exist" ;;
    not_created|deleted) ! vm_present || fail "the virtual machine exists" ;;
    stopped) [ "$(vm_status)" = Stopped ] || fail "the virtual machine has the status '$(vm_status)', not Stopped" ;;
    started) [ "$(vm_status)" = Running ] || fail "the virtual machine has the status '$(vm_status)', not Running" ;;
    ran)
      expect_out "== Run inside the virtual machine =="
      expect_out "== Environment of the system '$SYS_NAME' ==" ;;
    ran_check)
      expect_out "== Run inside the virtual machine =="
      expect_no_out "== Installation ==" ;;
    uninstall_ran) expect_out "holds no tool of the script any more" ;;
    source)
      guest "test -f adversarial/install.sh" || fail "the virtual machine lacks the source"
      guest "! tar -tf adversarial-source.tar | grep -q '^\\.lake/'" \
        || fail "the archive of the source holds the directory .lake" ;;
    created_once)
      # shellcheck disable=SC2086
      [ "$(printf '%s\n' $VM_IDS | sort -u | grep -c .)" -eq 1 ] \
        || fail "the runs used the machines '$VM_IDS', not one machine" ;;
  esac
}

# The five tests of a system start from a machine without the tools of the
# cases.
harness_end() {
  if [ "$GUEST_READY" -eq 1 ]; then
    guest_task "state new" >> "$GUEST_LOG" 2>&1
    guest "rm -rf $GUEST_TREE .adversarial-test-elan .adversarial-test-packages" >> "$GUEST_LOG" 2>&1
    GUEST_READY=0
  fi
}
