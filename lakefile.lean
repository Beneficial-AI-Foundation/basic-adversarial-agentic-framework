import Lake
open System Lake DSL

package adversarial

/-- The backends. The package `aibackend` provides the Claude API client, the
Claude CLI backend, the key handling and the TLS checks. -/
require aibackend from git
  "https://github.com/Beneficial-AI-Foundation/lean-aibackend.git" @ "main"

/-- The link arguments of libcurl. Lake passes the static C shim of
`aibackend` on to this package, but not its link arguments, so this file
states them. Lean's bundled linker searches the directories of its own
toolchain alone.

On macOS the SDK holds the library, so the arguments name the directory of
the SDK. On Linux they name the file that `cc -print-file-name=libcurl.so`
reports. A `-L` with a directory of the distribution would also resolve `-lc`
to the glibc of the distribution, in place of the glibc that Lean ships. The
definition follows pull request 9 of `lean-aibackend`. The test of the system
is inside `run_io`, so that no branch starts a command that the system
lacks. -/
def curlLinkArgs : Array String := run_io do
  if Platform.isOSX then
    let out ← IO.Process.output { cmd := "xcrun", args := #["--show-sdk-path"] }
    return #["-L", out.stdout.trimAscii.toString ++ "/usr/lib", "-lcurl"]
  else if Platform.isWindows then
    return #["-lcurl"]
  else
    let out ← IO.Process.output {
      cmd := "sh"
      args := #["-c", "command -v cc > /dev/null 2>&1 && cc -print-file-name=libcurl.so"] }
    let path := System.FilePath.mk out.stdout.trimAscii.toString
    if path.isAbsolute then return #[path.toString] else return #["-lcurl"]

lean_lib Adversarial

/-- Runs the pull request flow on the claims of a JSON file. -/
@[default_target]
lean_exe prove where
  root := `Prove
  moreLinkArgs := curlLinkArgs

/-- The application scenarios, with the simulated assistants of `tests/mock_server.py`. -/
lean_exe scenarios where
  root := `Scenarios
  srcDir := "tests"
  moreLinkArgs := curlLinkArgs

/-- Checks the environment. The script `install.sh` holds the requirements of
every operating system, so this script runs `sh install.sh --check`. Usage:
`lake run check`. -/
script check do
  let path := (← getRootPackage).dir / "install.sh"
  let child ← IO.Process.spawn { cmd := "sh", args := #[path.toString, "--check"] }
  child.wait

/-- The test driver. It builds and runs the executable `scenarios`. -/
@[test_driver]
script test args do
  let child ← IO.Process.spawn { cmd := (← getLake).toString, args := #["exe", "scenarios"] ++ args.toArray }
  child.wait
