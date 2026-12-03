# The install script

The script `install.sh` checks the environment, offers to install the missing
tools, builds the package and runs its tests. This file holds its details.
The [README](../README.md) holds the short path.

## Tools

The package needs the tools of `lean-aibackend`, and `git`, with which Lake
fetches `lean-aibackend`.

| Tool | Requirement |
| --- | --- |
| `elan` | Installs the Lean version of `lean-toolchain`, and `lean` for the scenarios |
| A C compiler, as `cc` | Builds the C shim of `lean-aibackend` |
| libcurl | Version 7.85.0 or later, with TLS support, its headers and `curl-config` |
| `python3` with the `ssl` module, and `openssl` | Run the scenarios |
| `git` | Fetches `lean-aibackend` |

The installation itself has prerequisites, such as a package manager and a
network connection. The script checks them before the first installation,
and it installs nothing when one is unmet. The [README](../README.md) lists
every dependency, and the file `install/os/<name>.md` of a system states its
prerequisites.

The command `curl-config --version` prints the version of libcurl. On macOS
the Command Line Tools for Xcode provide every tool but `elan`.

Without the script, three commands build and test the package on a system
that holds the tools.

```
git clone https://github.com/Beneficial-AI-Foundation/basic-adversarial-agentic-framework.git
cd basic-adversarial-agentic-framework
lake test
```

## Options

```
sh install.sh               # check, offer to install, build, test
sh install.sh --check       # check only, also as `lake run check`
sh install.sh --yes         # install the missing tools without a question
sh install.sh --uninstall   # remove the tools that the script installed
```

The script has four phases.

1. It checks the tools of the table above.
2. With unmet requirements it prints the plan for each one and asks whether
   to install the tools. Any answer but `y` cancels.
3. It builds `prove` and `scenarios`. A failed build ends with a report that
   holds the first errors, a diagnosis and a course of action.
4. After a successful build it runs `lake test`.

## Exit codes

| Exit code | Meaning |
| --- | --- |
| 0 | The package is built and its tests pass |
| 1 | The environment is not ready |
| 2 | The user cancelled |
| 3 | The build failed |
| 4 | The tests failed |
| 64 | Wrong usage |

## Removal

The option `--uninstall` of `install.sh` removes the tools that the script
installed, and no tool that existed before. The file `~/.adversarial-install`
records them.

## Systems

The requirements are the same on every operating system. The installation of
a tool differs, so each system has an OS dependent installation script
`install/os/<name>.sh`. The file `install/os/template.sh` states the
functions of an OS dependent installation script. A system with such a script
has notes in `install/os/<name>.md`. On a system without an OS dependent
installation script, `install.sh` checks, builds and tests, but it installs
nothing.

## Virtual machines

With the option `--vm` the script runs itself inside a virtual machine of the
system, so the host stays unchanged.

```
sh install.sh --vm --yes               # a new virtual machine of this system
sh install.sh --vm --os <name> --yes   # a virtual machine of another system
```

The OS dependent installation script of a system states the image of its
virtual machine, through the function `os_vm_image`. A provider of virtual
machines is a file `install/vm/<name>.sh`, whose functions
`install/vm/template.sh` states. The variable `INSTALL_VM` selects the
provider. The default is `lima`, the provider over
[Lima](https://lima-vm.io/). The host shares no directory with the virtual
machine. The script copies the source into it as an archive.

The provider is the test environment of the package, so the script sets it
up as well. It checks the provider on the host. With a provider that is not
ready, it prints the plan of the OS dependent installation script of the host
and asks whether to install it. It prints the configuration of the virtual
machine before the creation. The provider `lima` creates a machine with 4
processors, 8 GiB of memory, a disk of 60 GiB and no mount. The variables
`LIMA_CPUS`, `LIMA_MEMORY` and `LIMA_DISK` change the three sizes.

## Tests of the script, for a developer

A user of the framework does not run these tests. The command
`sh install.sh` is all that a user needs. The tests serve a developer, who
checks with them whether a modification affects the installation.

| Run | Purpose |
| --- | --- |
| `sh tests/install/run.sh mock` | Tests the general script `install.sh`, with a stub of every tool. It tests no OS dependent installation script |
| `sh tests/install/run.sh <name>` | Tests the OS dependent installation script of the system `<name>`, inside a virtual machine of that system |

Every system runs the same cases, with its own bindings. The command
`sh tests/install/run.sh <name>` runs them for the system `<name>`.

The cases are the 45 cases of `tests/install/framework_cases.sh` and five
tests of a system. A case holds no detail of a system. It names a state of
the system, the faults of a run and the expected facts.

1. The system `mock` binds a case to stubs of every tool. Its run tests the
   universal part of `install.sh` on any host, in no virtual machine. It
   installs nothing and builds nothing.
2. A real system binds the same case to real tasks inside its virtual
   machine, and no mock runs there. A state is a real state of the machine,
   and a fault is a real fault. The file
   `tests/install/systems/<name>_guest.sh` holds these tasks, and the file
   `tests/install/systems/<name>.sh` holds the values of the system. A case
   without a real task on a system counts as not applicable, with its
   reason.

The variable `CASES_ONLY` holds a regular expression that selects cases by
their name.

After the tests of a real system the script removes its tools from the
virtual machine, then shuts the machine down, so the next test starts from a
system without them. The option `--keep` of `run.sh` leaves the machine
running. The option `--vm-reset` of `install.sh` does the same after one run.

The mock system and the real systems exist side by side. Without an
argument, `sh tests/install/run.sh` selects the system of the host, when the
file of that system exists. Otherwise it selects the mock system.

A real system keeps its own files, so that the branches of the systems merge
without a conflict. They are the OS dependent installation script
`install/os/<name>.sh`, the values `tests/install/systems/<name>.sh` and the
notes `install/os/<name>.md`, which state what that script does and which
runs tested it.

## What the tests of the package cover

The install script and `lake test` test the infrastructure only. Their six
scenarios use the simulated assistants of `tests/mock_server.py`, so they
need no AI. The scenario `book` checks that the 17 accepted Lean files of
`book/results` still pass the Lean check. It does not produce those files.

A run with real agents needs a Claude backend, which the README describes. No
script of this package configures a backend. The install script neither
stores a key nor installs the `claude` CLI. The executable `prove` checks the
`ffi` backend at its start. Without a key it stops before the first issue
and prints the command of the README that stores the key on the system.
