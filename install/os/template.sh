# The template of the OS dependent installation script of an operating system.
#
# The script install.sh sources the file install/os/<name>.sh, where <name> is
# macos, linux or windows. An OS dependent installation script runs under a
# POSIX shell. It defines the functions below. Each function is optional,
# apart from os_install.
#
# The universal requirements have these identifiers.
#   git elan cc libcurl python3 openssl
# The script install.sh checks them itself. An OS dependent installation
# script states how its system installs each one.

# Prints the identifiers of the further requirements of this system, separated
# by spaces. An identifier consists of letters, digits and underscores.
os_requirements() {
  echo ""
}

# Prints the title of the further requirement $1.
os_requirement_title() {
  echo "$1"
}

# Checks the further requirement $1. A failed check prints its reason on the
# standard output and returns 1.
os_check() {
  echo "the template checks no requirement"
  return 1
}

# Prints, in one line, how this system installs the requirement $1. The user
# reads the line before the question about the installation.
os_install_plan() {
  echo "the template installs nothing"
}

# Checks what the installation of the requirements in the arguments needs
# itself, such as a package manager, the rights of an administrator or a
# network connection. The function prints one line per unmet prerequisite.
# The script install.sh calls it before the question about the installation,
# and it installs nothing when the function prints a line.
os_install_prerequisites() {
  :
}

# Installs the requirement $1, which is universal or of this system. With the
# option --vm on this host, $1 is also the name of the provider of virtual
# machines, for instance lima. The
# function returns 0 after a successful installation. The script install.sh
# checks every requirement again afterwards.
os_install() {
  return 1
}

# Prints, in one line, how this system removes the requirement $1.
os_uninstall_plan() {
  echo "the template removes nothing"
}

# Removes the requirement $1, which install.sh installed before through
# os_install. The option --uninstall of install.sh calls the function only
# for such a requirement. The function returns 0 when the tool is gone.
os_uninstall() {
  return 1
}

# Reads the log $1 of a failed build. For each cause that this system knows,
# the function calls
#   diagnosis "<the cause>" "<the course of action>"
os_diagnose() {
  :
}

# Prints the image of the virtual machine of this system, for the provider $1,
# for instance lima. The option --vm of install.sh passes the image to the
# function vm_create of the provider. The function prints nothing for a
# provider that this system does not know.
os_vm_image() {
  echo ""
}
