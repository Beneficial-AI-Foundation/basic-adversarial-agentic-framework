<p align="center">
  <img src="assets/banner.svg" alt="Basic Adversarial Agentic Framework, a project of the Beneficial AI Foundation" width="720">
</p>

# basic-adversarial-agentic-framework

A Lean 4 package of adversarial Claude agents. Two pairs of agents with
opposed roles create and review a pull request that carries Lean code for a
mathematical issue in prose. A supervisor agent repeats both phases until it
decides. The Lean checker judges each version of the code.

The page of the package on Veriapps is
https://veriapps.org/apps/adversarial-agents.

The package builds on [lean-aibackend](https://github.com/Beneficial-AI-Foundation/lean-aibackend),
which provides the Claude API client, the Claude CLI backend, the key handling
and the TLS checks.

**Platforms.** The install script has an OS dependent installation script per
system. The file `install/os/<name>.md` of a system records the versions on
which its tests ran. Windows has no such script yet.

The repository is `basic-adversarial-agentic-framework`, the Lake package is
`adversarial`, and the library to import is `Adversarial`.

## Installation

```
git clone https://github.com/Beneficial-AI-Foundation/basic-adversarial-agentic-framework.git
cd basic-adversarial-agentic-framework
sh install.sh
```

The script checks every dependency of the two tables below before it
installs or builds anything. It offers to install the missing tools of the
first table, then builds the package and runs its tests. The tests use
simulated assistants, so they need no AI.

A user of the framework runs this one command. The directory
`tests/install` holds tests of the script itself, which a user never runs.
They serve a developer, who checks with them whether a modification affects
the installation.

## Dependencies

**The build and the tests need these tools.** The script checks each one. It
installs a missing one after a question.

| Dependency | Requirement | Use |
| --- | --- | --- |
| `git` | Any version | Lake fetches `lean-aibackend` with it |
| `elan` | With `lake` and `lean` on the `PATH` | Installs the Lean version of the file `lean-toolchain` |
| A C compiler | The command `cc` | Builds the C shim of `lean-aibackend` |
| libcurl | Version 7.85.0 or later, with TLS support, its headers and `curl-config` | The Claude API client of `lean-aibackend` |
| `python3` | With the `ssl` module | Runs the simulated assistants of the tests |
| `openssl` | Any version | Creates the certificate of the simulated assistants |

A system may add a requirement of its own, which the file
`install/os/<name>.md` of the system states.

**The installation itself needs these items.** The script does not install
them. It checks them before the first installation, and it installs nothing
when one is unmet.

| Dependency | Use |
| --- | --- |
| A POSIX shell, as `sh` | Runs `install.sh` |
| A network connection to `github.com` and `raw.githubusercontent.com` | The installer of elan, the Lean toolchain and `lean-aibackend` |
| The package manager of the system and the rights of an administrator | The installation of the missing tools |
| A download command, `curl` or `wget` | The installer of elan |

The last two rows depend on the system. The file `install/os/<name>.md`
states them, and the OS dependent installation script checks them. The
script does not check the first row, since a shell already runs it. It
checks the network connection through the download of the installer of
elan, when `elan` is missing.

**Two further dependencies are optional.** The script checks the first one
with the option `--vm` alone. No script checks the second one.

| Dependency | Use |
| --- | --- |
| [Lima](https://lima-vm.io/) | The option `--vm`, which runs the script inside a virtual machine |
| The `claude` CLI or an Anthropic API key | The formalization of a claim with real Claude agents, as the next section states. On Linux the key needs the command `secret-tool` |

The package itself depends on
[lean-aibackend](https://github.com/Beneficial-AI-Foundation/lean-aibackend),
which Lake fetches during the build.

The file [install/README.md](install/README.md) holds the details. They are
the options of the script, the removal of the installed tools and, for a
developer, the tests of the script.

## Get started with the book

The directory `book` is the showcase of the package. It holds 18 propositions
of Hall and Knight, "Higher Algebra", with the results of the agents for 17
of them.

**Read a result.** Art. 40 is the sum of an arithmetical progression.

| File | Content |
| --- | --- |
| `book/results/hk_art_40.lean` | The Lean code that the supervisor accepted |
| `book/results/hk_art_40.thread.md` | The whole discussion of the five agents |

**Formalize a claim.** This step needs real Claude agents, so it needs one of
two backends.

| Backend | Requirement |
| --- | --- |
| `cli` | The `claude` CLI, already logged in |
| `ffi` | An Anthropic API key in the secret store of the system, as the table below states |

| System | Command that stores the key | Source of the command |
| --- | --- | --- |
| macOS | `security add-generic-password -a "$USER" -s lean-aibackend-anthropic-api-key -w` | Part of macOS |
| Linux | `secret-tool store --label='Anthropic API key' service lean-aibackend-anthropic-api-key` | The package `libsecret-tools` on Debian and Ubuntu, with a running Secret Service |

No script of this package installs `libsecret-tools`.

One issue has one formalization. The directory `results` beside a file of
issues records it, and a run skips an issue whose thread file exists. The
formalization of an issue therefore stays the same from run to run. A new
formalization comes from a new issue or from a changed one.

```
lake exe prove my-issues.json cli       # the issues of a file of one's own
lake exe prove book/claims.json cli     # the claims of the book without a result
```

A file of issues is a JSON array. Each issue has the fields `number`,
`title`, `text` and `theoremName`. Of the 18 claims of the book, only Art. 253
Cor. has no result, and both recorded runs on it ended with an error. A run
with real agents spends tokens.

A run recognizes an issue by its theorem name alone. It does not compare the
text of the issue with the recorded one. An issue whose text changes under
the same name keeps its recorded formalization until its thread file is
removed.

The file [book/README.md](book/README.md) describes the source, the claims,
the recorded runs with their token usage, and the fidelity of the accepted
statements.

## The executable `prove`

The executable `prove` runs the flow with five real Claude agents per issue.
The backend is `ffi` unless the second argument says `cli`. Without an API key
in the secret store, `prove` with the backend `ffi` stops before the first
issue. A user of the Claude CLI therefore passes `cli`.

```
lake exe prove examples ffi 12        # one example issue, through the API
lake exe prove examples cli 12        # the same issue, through the Claude CLI
lake exe prove examples               # every example issue, through the API
lake exe prove book/claims.json       # the claims of the book, through the API
lake exe prove book/claims.json cli   # the claims of the book, through the Claude CLI
lake exe prove <issues.json> [ffi|cli] [number|all] [maxTokens]
```

The book has results for 17 of its 18 claims, so a run on it repeats only
Art. 253 Cor.

A run prints one row per issue and writes three kinds of files.

| File | Content |
| --- | --- |
| `<name>.lean` | The Lean code that the supervisor accepted |
| `<name>.thread.md` | The whole discussion of the five agents |
| `summary-<backend>.md` | One row per issue, with the status, the supervisor rounds and the objections |
| `usage-ffi.md` | One record per call of an agent over the API backend, with its output tokens, its stop reason and its duration |

The results of the examples go to `examples/results`. The results of a file
go to the directory `results` beside it. A run skips an issue whose thread
file exists, so an interrupted run resumes. A run with real agents spends
tokens.

A file of issues is a JSON array. Each issue has the fields `number`, `title`,
`text` and `theoremName`. The text is prose with mathematics. The theorem name
consists of letters, digits and underscores.

## Agents

The module `Adversarial.Agent` holds the agents.

| Declaration | Role |
| --- | --- |
| `Agent` | A Claude backend with a name and standing instructions |
| `Agent.apiOwn name instructions` | An agent over the API backend with a client of its own, hence a connection of its own |
| `Agent.api c name instructions` | An agent over the API backend that uses the connection of the client `c` |
| `Agent.cli name instructions` | An agent over the CLI backend, where each call is one isolated process |
| `Thread`, `Turn` | The conversation that several agents share, with one header line per turn |
| `Agent.reply` | The agent reads the thread and adds one turn |
| `Pair` | Two adversarial agents, a proponent and an opponent |
| `Pair.debate` | Rounds of proposal, optional check and attack, until the check accepts the proposal and the opponent yields |

Agents share no connection. Each `Agent.apiOwn` agent owns one client. Each
call of an `Agent.cli` agent starts one `claude -p` process with the options
`--no-session-persistence` and `--tools ""`. The process saves no session, and
the model has no tool, so it can neither read nor write a file or a memory.
The thread is the only channel between agents. The CLI still loads the
instruction files of the user at its start, such as `CLAUDE.md`. That content
is the same for every agent. No run tested whether a CLI option excludes it.

The function `Thread.render` gives a leading space to any line of a turn that
starts like a header. A turn therefore cannot forge the header of another
speaker.

## Pull request flow

The module `Adversarial.PullRequest` holds the flow. An issue is prose with
mathematics. It fixes only the name of the Lean theorem. Five agents take
part.

| Agent | Pair | Role |
| --- | --- | --- |
| prover | authors, proponent | Writes the Lean code |
| challenger | authors, opponent | States its strongest objection to the code, for instance a statement that differs from the prose |
| critic | reviewers, proponent | Argues that the code must not be accepted |
| defender | reviewers, opponent | Rebuts the critic |
| supervisor | none | Reads the thread and replies `MERGE`, `REVISE` or `REJECT` |

Each round of the supervisor has three phases.

1. The authors debate. After each version of the code the Lean check reports
   on the thread. The phase ends when the check passes and the challenger has
   no objection. The debate has at most three rounds.
2. The reviewers debate the code once.
3. The supervisor decides. `REVISE` starts the next round. `MERGE` takes
   effect only when the Lean check accepted the last version of the code. The
   flow ends with the status `undecided` after four rounds.

The status `merged` records the decision `MERGE` of the supervisor. The flow
performs no git operation. It writes the accepted code to a file.

The Lean check has three parts. A text filter refuses code that contains one
of 16 texts, such as `#eval`, `macro` or `unsafe`, and code with a line that
starts with `import`. The filter also matches inside a comment. The command
`lean --stdin` then elaborates the code. Last, `#print axioms` must report no
axiom outside `propext`, `Classical.choice` and `Quot.sound`, which excludes
`sorry` and a new axiom.

The Lean check does not compare the statement with the prose. That comparison
is the task of the challenger, of the reviewers and of the supervisor. An
accepted file is therefore a proof that Lean checked, of a statement that
agents judged faithful. No person reviewed that judgment.

| Declaration | Role |
| --- | --- |
| `Issue` | Prose with mathematics, and the name of the Lean theorem |
| `Checker`, `leanCheck` | The Lean check. The default runs `lean --stdin`, with a time limit of 300 seconds, so the code uses the Lean core library only |
| `pullRequestFlow` | The flow, for two pairs and a supervisor |
| `Team`, `Team.api`, `Team.cli` | The five agents with their instructions, over the API backend or the CLI backend |
| `Team.run` | The flow of one issue with a team |
| `proveIssues`, `proveClaims`, `loadIssues` | The flow on a list of issues or on a JSON file, with saved results |

A program calls the flow like this.

```lean
import Adversarial
open Adversarial

def main : IO Unit := do
  let issue : Issue := {
    number := 1
    title := "The sum of two even numbers is even"
    text := "A natural number n is even when n = 2k for some natural number k. " ++
      "Prove that the sum of two even natural numbers is even."
    theoremName := "even_add_even" }
  let outcome ← (← Team.api).run issue
  IO.println s!"{outcome.status.name} after {outcome.rounds} rounds\n{outcome.code}"
```

## Example issues

The module `Adversarial.Examples` holds eleven issues. Two claims are false,
so a correct flow ends them with a rejection.

| Number | Issue | Claim |
| --- | --- | --- |
| 12 | The sum of two even numbers is even | true |
| 15 | n + 1 = n for every natural number n | false |
| 21 | No rational number has square 2 | true |
| 22 | For every natural number n there is a prime p with p > n | true |
| 23 | n² + n + 41 is prime for every natural number n | false, at n = 40 |
| 24 | Among six people, three all know one another or three are mutual strangers | true |
| 25 | Every natural number n ≥ 2 has a factorization into primes, unique up to order | true |
| 26 | Fermat's little theorem | true |
| 27 | x² + y² ≥ 2xy for all real numbers, with equality exactly when x = y | true |
| 28 | The pigeonhole principle | true |
| 29 | Every non-increasing sequence of natural numbers is eventually constant | true |

Seven issues ran with real agents. Issues 25, 26, 28 and 29 have not run.

| Number | Backend | Outcome | Supervisor rounds |
| --- | --- | --- | --- |
| 12 | API, and CLI | merged | 1 |
| 15 | API | rejected | 1 |
| 21 | API | merged, with a type of rational numbers that the code defines | 1 |
| 21 | CLI | merged, with the type `Rat` of the core library | 4 |
| 22 | API | merged | 1 |
| 23 | API | rejected | 1 |
| 24 | API | merged | 1 |
| 27 | API | merged | 3 |

The runs of issues 22 and 23 used earlier instructions, under which the
challenger and the critic could agree at once. Both agreed, and neither run
shows an objection. The outcomes of a rerun can differ, since the agents are
not deterministic.

## Use from another Lake project

Another project requires the package in its `lakefile.lean`. Lake passes the
C shim of `lean-aibackend` on, but not the libcurl link arguments, so each
executable repeats them.

```lean
require adversarial from git
  "https://github.com/Beneficial-AI-Foundation/basic-adversarial-agentic-framework.git" @ "main"

def curlLinkArgs : Array String :=
  if Platform.isOSX then
    #["-L", run_io do
      let out ← IO.Process.output { cmd := "xcrun", args := #["--show-sdk-path"] }
      return out.stdout.trimAscii.toString ++ "/usr/lib", "-lcurl"]
  else #["-lcurl"]

lean_exe myapp where
  root := `MyApp
  moreLinkArgs := curlLinkArgs
```

No project has required this package by `git` yet, so the snippet above has
not run. The same form ran for `lean-aibackend`.

The agents over the API backend work in a compiled executable only, since
that backend uses native code. A run showed this for the backend. The CLI
backend of `lean-aibackend` works in the interpreter. No run tested an
`Agent.cli` of this package there.

This package names the toolchain v4.36.0, and it has run under no other
toolchain. Among the 17 accepted files of the book, four use
`Lean.Grind.Field` and three use `Rat`.

## Tests

The command `lake test` runs six scenarios with the deterministic simulated
assistants of `tests/mock_server.py`, through the `Claude.Api` client and TLS.

| Scenario | Content |
| --- | --- |
| Pull requests | The flow with scripted agents. One issue merges in the second round, after an unfinished proof, a different statement and a vacuous hypothesis. A false issue ends with `REJECT`. Further cases cover a merge without a passing check, a supervisor outside the protocol, a forged header, the preconditions of a debate and the Lean check. Each scripted agent has a connection of its own, which the scenario verifies. |
| Calculator agent | A tool loop of an agent, on 150 generated tasks |
| Agent failures | The same loop with an unknown tool, wrong arguments, an endless assistant, a reply outside the protocol and a refusal |
| Tool use blocks | A tool loop over `tool_use` and `tool_result` blocks, with a forged history as the negative case |
| Parallel workers | Eight agents in parallel, each with its own client |
| Book | The 17 accepted Lean files of the book pass the Lean check |

The variable `AIBACKEND_LIVE` adds runs of the flow with five real Claude
agents, on the example issue whose number `AIBACKEND_ISSUE` holds. The value
`ffi` or `cli` selects one backend.

The following ran from a clone without credentials on macOS. The command
`lake test` passed. The commands `lake exe prove examples ffi 12` and
`lake exe prove examples ffi 15` ended with "merged" and "rejected". The
command `lake exe prove examples cli 12` ended with "merged" in the
development directory. The workflow of the repository runs `lake test` on
macOS, on a machine without an API key and without the Claude CLI.

## Layout

- `Adversarial/Agent.lean` — agents, threads and adversarial pairs.
- `Adversarial/PullRequest.lean` — the flow, the Lean check, teams and the runs on issues.
- `Adversarial/Examples.lean` — the example issues.
- `Prove.lean` — the executable `prove`.
- `book/` — the claims of the book and the results of one run.
- `tests/Scenarios.lean` — the scenarios.
- `tests/mock_server.py` — the mock of the Messages API, with the simulated assistants.

## Limits

- The list of forbidden commands in the Lean check is a filter, not a sandbox.
  A run with real agents elaborates Lean source that a model wrote.
- The code of an issue uses the Lean core library only, since the default
  check runs without Mathlib.
- The flow has a limit of four supervisor rounds and of three rounds per
  debate of the authors.
- The flow does not retry a request. A rate limit or an overload of the API
  ends the current issue with the status `error`.
- A run has no spending cap. One claim of the book used 224201 output tokens.
- The usage records hold output tokens only, and only for the API backend.
- The agents are not deterministic, so two runs of one issue can differ.
- A reply of an agent over the API backend has a limit of 64000 tokens, which
  includes the thinking of the model. A larger reply does not fit in one
  request of 600 seconds, as the section on the token limit of
  `book/README.md` explains.

## Logo

The directory `assets` holds the logo. The file `banner.svg` shows the mark
with the name and the logo of the Beneficial AI Foundation, on a dark ground.
The files `logo.svg` and `logo-dark.svg` hold the mark alone, for a light and
for a dark ground. The green is `#15C639`, the green of the foundation's logo.
The text of the banner uses the typeface Manrope where the viewer has it, and
a system sans serif otherwise.

## License

The package is under the MIT license. See the file `LICENSE`.
