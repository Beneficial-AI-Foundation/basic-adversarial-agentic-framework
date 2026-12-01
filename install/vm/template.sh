# The template of a provider of virtual machines.
#
# The option --vm of install.sh sources the file install/vm/<name>.sh, where
# <name> is the value of the variable INSTALL_VM, which is lima by default. A
# provider runs under a POSIX shell. It defines every function below.
#
# The image of a virtual machine comes from the OS dependent installation
# script of the operating system, through its function os_vm_image. The
# provider is the test environment of the package, so its configuration is
# part of this file.

# Prints the title of the provider, as the check of the test environment
# shows it.
vm_title() {
  echo "the template"
}

# Prints the configuration of a new virtual machine, one setting per line.
vm_configuration() {
  :
}

# Checks that the provider is ready on the host. With a provider that is not
# ready, install.sh asks the OS dependent installation script of the host for
# the installation, through os_install_plan and os_install with the name of
# the provider. A failed check prints its reason on the standard output and
# returns 1.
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

# Starts the virtual machine $1 when it is shut down. The function returns 0
# for a machine that runs.
vm_start() {
  return 1
}

# Shuts the virtual machine $1 down. The machine keeps its disk.
vm_stop() {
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
