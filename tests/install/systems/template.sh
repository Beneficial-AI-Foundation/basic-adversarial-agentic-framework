# The template of the test file of a system, for tests/install/run.sh.
#
# The file tests/install/systems/<name>.sh states the values of the system
# <name> and the way to run install.sh on it. The cases of run.sh are the same
# for every system. Only these values differ.
#
# A real system sources tests/install/systems/vm.sh for the four functions, so
# its file holds the two values alone.

# The titles of the requirements that a new system lacks, one per line. A
# title is the text that install.sh prints after the word "missing".
SYS_MISSING=""

# Texts of the plans that install.sh prints for a new system, one per line.
SYS_PLANS=""

# Starts the case $1 on a new system, without the tools of SYS_MISSING.
sys_new() {
  CASE=$1
  CASES=$((CASES + 1))
}

# Starts the case $1 on the system of the previous case.
sys_case() {
  CASE=$1
  CASES=$((CASES + 1))
}

# Runs install.sh on the system, with the standard input $1 and with the
# arguments after it. The function sets CODE to the exit code and OUT to the
# file that holds the output.
sys_run() {
  CODE=1
}

# Removes the system.
sys_end() {
  :
}
