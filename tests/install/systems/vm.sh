# The four functions of a real system, for tests/install/run.sh. They run
# install.sh inside the virtual machine that the subscript of the system
# states. The first run of a new system creates the machine. Each later run
# uses it. The variable INSTALL_VM selects the provider.

VM_NEW=1
VM_RUNS=0

sys_new() {
  CASE=$1
  CASES=$((CASES + 1))
  VM_NEW=1
}

sys_case() {
  CASE=$1
  CASES=$((CASES + 1))
}

sys_run() {
  input=$1; shift
  VM_RUNS=$((VM_RUNS + 1))
  OUT=$BASE/run-$VM_RUNS.log
  if [ "$VM_NEW" -eq 1 ]; then reuse=; VM_NEW=0; else reuse=--vm-reuse; fi
  echo "case: $CASE (install.sh --vm --os $SYSTEM $reuse $*)"
  # shellcheck disable=SC2086
  printf '%s' "$input" | sh "$ROOT/install.sh" --vm --os "$SYSTEM" $reuse "$@" > "$OUT" 2>&1
  CODE=$?
  echo "      exit code $CODE"
}

# Deletes the virtual machine after a run without a failure, unless the
# option --keep is set. A failed run leaves the machine for an inspection.
sys_end() {
  if [ "$KEEP" -eq 0 ] && [ "$FAILURES" -eq 0 ]; then
    sh "$ROOT/install.sh" --vm --os "$SYSTEM" --vm-reuse --vm-delete --check > /dev/null 2>&1
  fi
}
