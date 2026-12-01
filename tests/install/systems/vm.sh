# The four functions of a real system, for tests/install/run.sh. They run
# install.sh inside the virtual machine that the OS dependent installation
# script of the system states. A run uses the machine when it exists and
# creates it otherwise. The variable INSTALL_VM selects the provider.

VM_RUNS=0

# A new system is the virtual machine without the tools that an earlier run
# installed. The first case verifies that the tools are absent.
sys_new() {
  CASE="the preparation of the virtual machine"
  sys_run "" --uninstall --yes
  CASE=$1
  CASES=$((CASES + 1))
}

sys_case() {
  CASE=$1
  CASES=$((CASES + 1))
}

sys_run() {
  input=$1; shift
  VM_RUNS=$((VM_RUNS + 1))
  OUT=$BASE/run-$VM_RUNS.log
  echo "case: $CASE (install.sh --vm --os $SYSTEM --vm-reuse $*)"
  printf '%s' "$input" | sh "$ROOT/install.sh" --vm --os "$SYSTEM" --vm-reuse "$@" > "$OUT" 2>&1
  CODE=$?
  echo "      exit code $CODE"
}

# Removes the tools that the tests installed in the virtual machine, then
# shuts it down, so that the next test starts from a system without them. The
# option --keep leaves the machine running, as the tests left it.
sys_end() {
  if [ "$KEEP" -eq 0 ]; then
    echo "reset: the script removes its tools from the virtual machine, then shuts it down"
    sh "$ROOT/install.sh" --vm --os "$SYSTEM" --vm-reuse --vm-reset --check > "$BASE/reset.log" 2>&1
    grep -q "is shut down" "$BASE/reset.log" \
      || { CASE="the reset of the virtual machine"; OUT=$BASE/reset.log; fail "the virtual machine is not shut down"; }
  fi
}
