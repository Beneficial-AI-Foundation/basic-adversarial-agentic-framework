# The template of a provider of virtual machines.
#
# The option --vm of install.sh sources the file install/vm/<name>.sh, where
# <name> is the value of the variable INSTALL_VM, which is lima by default. A
# provider runs under a POSIX shell. It defines every function below.
#
# The image of a virtual machine comes from the subscript of the operating
# system, through its function os_vm_image.

# Checks that the provider is ready on the host. A failed check prints its
# reason on the standard output and returns 1.
vm_provider_check() {
  echo "the template provides no virtual machine"
  return 1
}

# Returns 0 when a virtual machine with the name $1 exists.
vm_exists() {
  return 1
}

# Creates the virtual machine $1 from the image $2 and starts it. The function
# replaces an existing machine with that name. The host shares no directory
# with the machine.
vm_create() {
  return 1
}

# Copies the file $2 of the host to the path $3 of the virtual machine $1. A
# relative path starts at the home directory of the machine.
vm_put() {
  return 1
}

# Runs the shell command $2 inside the virtual machine $1, from the home
# directory of the machine. The standard input and the two outputs are those
# of the caller. The function returns the exit code of the command.
vm_run() {
  return 1
}

# Deletes the virtual machine $1.
vm_delete() {
  return 1
}

# Prints the commands that open a shell in the virtual machine $1 and that
# delete it.
vm_describe() {
  :
}
