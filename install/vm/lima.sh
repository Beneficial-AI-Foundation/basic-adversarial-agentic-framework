# The provider of virtual machines over Lima, https://lima-vm.io/.
#
# An image is an argument of `limactl start`, for instance a template such as
# template:<name>. The command `limactl start --list-templates` prints the
# templates.
#
# The variables below set the size of a new machine.
#   LIMA_CPUS     the number of processors, 4 by default
#   LIMA_MEMORY   the memory in GiB, 8 by default
#   LIMA_DISK     the disk in GiB, 60 by default

vm_title() {
  echo "Lima, with the command limactl"
}

vm_configuration() {
  echo "cpus     ${LIMA_CPUS:-4}"
  echo "memory   ${LIMA_MEMORY:-8} GiB"
  echo "disk     ${LIMA_DISK:-60} GiB"
  echo "mounts   none"
}

vm_provider_check() {
  limactl --version > /dev/null 2>&1 \
    || { echo "The command limactl is not available. Lima provides it, see https://lima-vm.io/."; return 1; }
}

vm_exists() {
  limactl list -q 2> /dev/null | grep -qx "$1"
}

vm_create() {
  if vm_exists "$1"; then limactl delete --force "$1" > /dev/null 2>&1; fi
  limactl start --name="$1" --tty=false --mount-none \
    --cpus "${LIMA_CPUS:-4}" --memory "${LIMA_MEMORY:-8}" --disk "${LIMA_DISK:-60}" "$2"
}

vm_put() {
  limactl copy "$2" "$1:$3"
}

vm_run() {
  limactl shell --workdir / "$1" sh -c "cd && $2"
}

vm_start() {
  if [ "$(limactl list --format '{{.Status}}' "$1" 2> /dev/null)" = Running ]; then return 0; fi
  limactl start --tty=false "$1"
}

vm_stop() {
  if [ "$(limactl list --format '{{.Status}}' "$1" 2> /dev/null)" != Running ]; then return 0; fi
  limactl stop "$1" > /dev/null 2>&1
}

vm_delete() {
  limactl delete --force "$1" > /dev/null 2>&1
}

vm_describe() {
  echo "The virtual machine '$1' is still running."
  echo "shell    limactl shell $1"
  echo "delete   limactl delete --force $1"
}
