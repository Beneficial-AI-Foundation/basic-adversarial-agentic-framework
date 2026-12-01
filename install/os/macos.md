# The install script on macOS

The file `install/os/macos.sh` is the OS dependent installation script of
`install.sh` for macOS.

## Requirements and plans

macOS adds one requirement to the universal ones. The command
`xcrun --show-sdk-path` must print the SDK path, which the definition
`curlLinkArgs` of `lakefile.lean` uses.

| Requirement | Plan of the OS dependent installation script |
| --- | --- |
| `elan` | Download the installer of elan, then run it with `--default-toolchain none` |
| `git`, `cc`, `python3`, the SDK path of `xcrun` | Install the Command Line Tools for Xcode once, through `softwareupdate -i` under `sudo`, without a dialog. The dialog of `xcode-select --install` is the fallback |
| libcurl, `openssl` | None. macOS provides both in `/usr/bin` |
| Lima, for the option `--vm` on a macOS host | Run `brew install lima` |

The installer of Homebrew installs the Command Line Tools with the same
`softwareupdate` method. Its script is at
https://raw.githubusercontent.com/Homebrew/install/HEAD/install.sh.

The command `sudo` asks for a password on the terminal. A macOS guest of Lima
stores the password of its user in the file `~/password`, which the OS
dependent installation script passes to `sudo`.

The wait for the dialog of the fallback lasts 1800 seconds at most. The
variables `MACOS_CLT_TIMEOUT` and `MACOS_CLT_POLL` change the wait and the
pause between two checks.

## Virtual machine

The virtual machine of macOS is the template `macos-26` of Lima. The values
of the tests are in `tests/install/systems/macos.sh`. The command
`sh tests/install/run.sh macos` runs the five tests of a system inside that
machine.

## Runs

Two runs tested the OS dependent installation script.

1. On macOS 26.5.1 on arm64, with libcurl 8.7.1, a run in a sandbox with a
   home directory without `elan` installed `elan`, built the package and
   passed the tests.
2. The command `sh tests/install/run.sh macos` passed its four tests of a
   system in a new virtual machine of Lima with macOS 26.6.2 on arm64.

The second run gave these results.

| Test | Result |
| --- | --- |
| A new system lacks tools | The check ended with the exit code 1. It reported five unmet requirements, which are `git`, `elan`, `cc`, `python3` and the SDK path of `xcrun`. It reported libcurl 8.7.1 and `openssl` as present |
| The user cancels | The exit code 2. A further check still reported the five unmet requirements |
| The script installs, builds and tests | The exit code 0, without a question and without a dialog |
| A second run asks nothing | The exit code 0 |

After the run the machine held the Command Line Tools 26.6 in
`/Library/Developer/CommandLineTools`, Apple clang 21.0.0, Python 3.9.6,
elan 4.5.0 and the executables `prove` and `scenarios`. That run predates the
fifth test, on the removal.

Three further runs in the same machine tested the removal.

1. The command `sh install.sh --uninstall --yes` ended with the exit code 0,
   in three runs. Each check afterwards reported the five requirements as
   unmet again.
2. After a removal, `sh install.sh --yes` installed the Command Line Tools
   26.6 and `elan` again, built the package and passed its six scenarios,
   with the exit code 0.
3. One run of the five tests of a system failed in its third test. The
   connection to the machine broke during `softwareupdate -i`, with the exit
   code 255. The cause is unknown, and the run of point 2 did not repeat it.

## Removal

The option `--uninstall` removes what the script installed on macOS.

| Requirement | Removal |
| --- | --- |
| `elan` | Run `elan self uninstall`, which removes `~/.elan` and the lines of elan in the shell profiles |
| `git`, `cc`, `python3`, the SDK path of `xcrun` | Remove the directory `/Library/Developer/CommandLineTools` under `sudo`, with the package receipts of the Command Line Tools, so that `softwareupdate` offers them again |
| Lima | Run `brew uninstall lima` |

## Limits

- A new macOS always holds libcurl and `openssl`, so no run tested a system
  without them.
- The OS dependent installation script does not read the version of macOS,
  and no run tested a version other than the two above.
- No run tested the fallback through the dialog of `xcode-select --install`.
- No run tested `sudo` with a password typed on a terminal. The virtual
  machine used the password file of Lima.
- No run tested the installation of Lima through Homebrew, nor its removal,
  since the tested host already had Lima.
- The five tests of a system have not passed in one run. The first four
  passed in one run, and separate runs covered the removal.
