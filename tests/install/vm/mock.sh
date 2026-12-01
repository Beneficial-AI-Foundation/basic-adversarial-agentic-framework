# A mock provider of virtual machines, for the tests of install.sh. Its
# machine is a directory of the host, and a command of the machine runs in a
# shell of the host. The file vm.calls records each call. The variables below
# select its behaviour.
#   MOCK_VM_UNAVAILABLE   when set, the provider is not ready before its
#                         installation
#   MOCK_VM_CREATE_FAIL   when set, the creation of a machine fails
#   MOCK_VM_STOP_FAIL     when set, the shutdown of a machine fails

vm_title() {
  echo "the mock provider"
}

vm_configuration() {
  echo "size     none"
}

# The mock OS dependent installation script installs the provider by the
# creation of a marker file.
vm_provider_check() {
  [ -z "${MOCK_VM_UNAVAILABLE:-}" ] || [ -f "$MOCK_STATE/vm-provider-installed" ] \
    || { echo "The mock provider is switched off."; return 1; }
}

vm_exists() {
  [ -d "$MOCK_STATE/vm/$1" ]
}

vm_create() {
  echo "create $1 $2" >> "$MOCK_STATE/vm.calls"
  [ -z "${MOCK_VM_CREATE_FAIL:-}" ] || return 1
  rm -rf "$MOCK_STATE/vm/$1"
  mkdir -p "$MOCK_STATE/vm/$1"
}

vm_put() {
  echo "put $1 $3" >> "$MOCK_STATE/vm.calls"
  cp "$2" "$MOCK_STATE/vm/$1/$3"
}

vm_run() {
  echo "run $1 $2" >> "$MOCK_STATE/vm.calls"
  (cd "$MOCK_STATE/vm/$1" && sh -c "$2")
}

vm_start() {
  echo "start $1" >> "$MOCK_STATE/vm.calls"
  [ -d "$MOCK_STATE/vm/$1" ]
}

vm_stop() {
  echo "stop $1" >> "$MOCK_STATE/vm.calls"
  [ -z "${MOCK_VM_STOP_FAIL:-}" ]
}

vm_delete() {
  echo "delete $1" >> "$MOCK_STATE/vm.calls"
  rm -rf "$MOCK_STATE/vm/$1"
}

vm_describe() {
  echo "The mock virtual machine '$1' remains."
}
