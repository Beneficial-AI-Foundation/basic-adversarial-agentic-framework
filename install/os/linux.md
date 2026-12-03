# The install script on Linux

The file `install/os/linux.sh` is the OS dependent installation script of
`install.sh` for Linux.

## Requirements and plans

Linux adds no requirement to the universal ones. The script installs through
`apt-get`, so it serves the distributions with that command, such as Ubuntu
and Debian. On another distribution it checks and reports, but it installs
nothing.

| Requirement | Plan of the OS dependent installation script |
| --- | --- |
| `elan` | Download the installer of elan, then run it with `--default-toolchain none` |
| `git` | Install the package `git` |
| `cc` | Install the packages `gcc` and `libc6-dev` |
| libcurl | Install the package `libcurl4-openssl-dev`, which provides the headers, `curl-config` and the file `libcurl.so` |
| `python3`, `openssl` | Install the package of the same name |
| Lima, for the option `--vm` on a Linux host | None. The page https://lima-vm.io/docs/installation/ states the installation |

The command `apt-get` runs under `sudo`, with the option `-y` and without
recommended packages. The user `root` needs no `sudo`.

The requirement on libcurl is the version 7.85.0 or later. The package of
the distribution decides whether the script can meet it.

| Distribution | libcurl of the distribution | Result |
| --- | --- | --- |
| Ubuntu 24.04 | 8.5.0 | The package `libcurl4-openssl-dev` meets the requirement |
| Ubuntu 22.04 | 7.81.0 | The package does not meet it. The script installs the package, then reports libcurl as unmet, and it does not build |

The two versions come from the README of `lean-aibackend`, as pull request
9 of that package states it. No run of this script measured them. The
script installs no libcurl from another source, so Ubuntu 22.04 needs a
libcurl 7.85.0 or later that the user provides, with its `curl-config` on
the `PATH`.

## Prerequisites of the installation

The installation itself needs the items below. The script does not install
them. It checks them before the first installation, and it installs nothing
when one is unmet.

| Prerequisite | Needed for |
| --- | --- |
| The commands `apt-get` and `dpkg-query` | A missing package |
| The command `sudo`, or a run as the user `root` | A missing package |
| The command `curl` or `wget` | A missing `elan` |
| A network connection to `raw.githubusercontent.com` | A missing `elan`. The check downloads the installer of elan |

## Key of the `ffi` backend

The `ffi` backend of the executable `prove` is optional. On Linux the
package `lean-aibackend` reads its key with the command
`secret-tool lookup service lean-aibackend-anthropic-api-key`. Debian and
Ubuntu provide `secret-tool` in the package `libsecret-tools`. The command
needs a running Secret Service, such as GNOME Keyring.

The install script does not install `libsecret-tools`, since the build and
the tests need no key. The command
`sudo apt-get install libsecret-tools` installs it. The command
`secret-tool store --label='Anthropic API key' service lean-aibackend-anthropic-api-key`
then stores the key.

## Link arguments

The definition `curlLinkArgs` of `lakefile.lean` names the file that
`cc -print-file-name=libcurl.so` reports. The linker of Lean searches the
directories of its own toolchain alone, so the argument `-lcurl` fails on
Linux with the error `unable to find library -lcurl`. The definition follows
pull request 9 of `lean-aibackend`, at
https://github.com/Beneficial-AI-Foundation/lean-aibackend/pull/9.

## Virtual machine

The virtual machine of Linux is the template `ubuntu-24.04` of Lima. A Linux
guest of Lima has no display, and no step of the script opens a dialog. The
values of the tests are in `tests/install/systems/linux.sh`. The command
`sh tests/install/run.sh linux` runs the five tests of a system inside that
machine.

## Runs

The command `sh tests/install/run.sh linux` ran on a macOS host on arm64
with Lima 2.3.0, in a virtual machine with Ubuntu 24.04.5 on arm64. Its last
run ended with the exit code 0 after about 25 minutes. It held 50 cases. 35
passed, and 15 were not applicable.

The 50 cases are the 45 cases of `tests/install/framework_cases.sh` and the
five tests of a system. Each case ran with the real bindings of Linux. The
file `tests/install/systems/linux_guest.sh` holds the real tasks.

| Element of a case | Real task on Linux |
| --- | --- |
| The state `ready` | `apt-get` installs `gcc`, `libc6-dev` and `libcurl4-openssl-dev`, and the installer of elan installs `elan` with the toolchain |
| The state `new` | `apt-get` removes every package that the new system did not hold, and the directory `~/.elan` leaves |
| A failed installation | A pin of `apt` leaves the package `libcurl4-openssl-dev` without a candidate |
| A failed removal | The command `apt-mark hold` holds the package `libcurl4-openssl-dev` |
| A failed link step | The file `libcurl.so` leaves its directory, while `curl-config` stays |
| A build failure of unknown cause | A source file receives a line that is not Lean |
| A failed test | An accepted file of the book receives a line that is not Lean |
| A provider that fails to create a machine | Lima receives a disk size that it rejects |

The 15 cases below were not applicable.

| Cases | Reason |
| --- | --- |
| A libcurl below 7.85.0, and a libcurl without TLS support | Ubuntu 24.04 offers no such package |
| A further requirement of the system | Linux adds none |
| Three cases of an OS dependent installation script that lacks a function, and the case of a script that states no virtual machine | The script of Linux defines every function |
| The option `--os` selects the system | This branch holds no script of another system |
| The build fails with an invalid configuration | Under the toolchain v4.36.0 a corrupt configuration file gives the error `invalid header`, not the error of the case |
| A virtual machine whose shutdown fails | No real task makes Lima fail to shut a machine down |
| Five cases of a provider that is not ready | The real task removes Lima from the host, which needs the consent of the user of the host |
| A script that knows another provider only | Lima is the only real provider |

Two earlier runs failed in cases of the option `--vm`. Both failures were
defects of `install.sh`, which the mock bindings did not show.

1. A call of the provider read the answer of the user from the standard
   input, so the run inside the machine received none. The calls of the
   provider now read `/dev/null`.
2. The command `limactl copy` uses `rsync`, which kept an older archive of
   the source of the same size and of the same second. The script now
   removes the old archive before the copy.

After the last run the machine held no tool, no source and no test file,
and it was shut down.

## Removal

The option `--uninstall` removes what the script installed on Linux.

| Requirement | Removal |
| --- | --- |
| `elan` | Run `elan self uninstall`, which removes `~/.elan` and the lines of elan in the shell profiles |
| `git`, `cc`, libcurl, `python3`, `openssl` | Remove, with `apt-get remove --purge` under `sudo`, the packages that `apt-get` installed for the requirement |

The script compares the installed packages before and after each
installation. It records the new ones, with the requirement, in the file
`~/.adversarial-install.apt`. A package that existed before stays. The
script refuses a removal that would also take away a package outside that
record.

## Limits

- No run tested a distribution other than Ubuntu 24.04.5, nor a processor
  other than arm64.
- No run recorded the versions of libcurl and of `gcc` in the machine.
- No run tested Ubuntu 22.04, whose libcurl is below the required version.
- The 15 cases above have no real run on Linux.
- A new Ubuntu 24.04 holds `git`, `python3` and `openssl`, so no run tested
  their installation or removal.
- No run tested a distribution without `apt-get`.
- No run tested an unmet prerequisite of the installation.
- No run tested the `ffi` backend on Linux, nor `secret-tool` in a machine
  without a display.
- No run tested `sudo` with a password. The guest of Lima needs none.
- No run tested a Linux host with the option `--vm`. The script installs no
  Lima there.
- No run tested the refusal of a removal that reaches a package outside the
  record.
