# Contributing to the Atiyah–Singer Index Theorem Project

Thank you for contributing! This guide is written for mathematicians who may never have used
Lean, containers or AI coding agents before. You need only a terminal and a few commands.

The project ships a ready-made **development environment**: a Podman container with Lean,
Mathlib, Lean Blueprint, LaTeX, Graphviz, Jekyll and the AI coding agent OpenCode. You do not
have to install any of these yourself, and they do not interfere with the rest of your computer.

## 1. Supported platforms

| Platform | Status |
| --- | --- |
| Linux (x86-64, Podman ≥ 4.4) | Primary platform. Host-side testing pending. |
| macOS (Apple silicon or Intel, Podman machine) | Expected to work; **not tested**. |
| Windows 10/11 (Podman Desktop, WSL 2) | Expected to work with the PowerShell scripts; **not tested**. |

Please report problems, and successes on untested platforms, to the maintainers.

## 2. Prerequisites

You need **Git**, **Podman** (rootless, i.e. used as your normal user, never with `sudo`),
about **20 GB** of free disk space and preferably **8 GB** of RAM or more.

- **Linux:** install Podman and Git with your package manager, for example
  `sudo apt install podman git` (Ubuntu 24.04 or later) or `sudo dnf install podman git` (Fedora).
- **macOS:** install [Podman Desktop](https://podman-desktop.io/) or run `brew install podman`, then
  create and start the Podman virtual machine once:
  ```bash
  podman machine init --cpus 4 --memory 8192 --disk-size 60
  podman machine start
  ```
  Git is available after running `xcode-select --install`.
- **Windows:** install [Git for Windows](https://git-scm.com/download/win) and
  [Podman Desktop](https://podman-desktop.io/), and let Podman Desktop create a Podman machine
  (it uses WSL 2). Use the PowerShell scripts `setup.ps1`, `start.ps1` and `stop.ps1` instead of
  the `.sh` scripts. If PowerShell refuses to run them, run
  `Set-ExecutionPolicy -Scope CurrentUser RemoteSigned` once.

Check that Podman works: `podman run --rm docker.io/library/hello-world`.

## 3. University of Potsdam API key and network

OpenCode uses the University of Potsdam's AI service at
`https://llm.ki.k8s.rz.uni-potsdam.de/v1`. Every contributor needs a **personal API key**:

1. Request a key for the University of Potsdam AI/LLM service through the university's
   official channels (you need a university account). Ask the project maintainers if you are
   unsure where to apply.
2. Keep the key private. Never paste it into files in this repository, into chat messages or
   into issues.

The setup script asks for the key once and stores it as a **Podman secret** on your computer.
It is never written into the repository, the container image or any configuration file. To
replace it later, run `./setup.sh --api-key` (Windows: `.\setup.ps1 -ApiKey`).

**Network:** the service may be reachable only from the university network. When working
elsewhere, connect to the university VPN first. You can check access with
`curl -s -o /dev/null -w '%{http_code}\n' https://llm.ki.k8s.rz.uni-potsdam.de/v1/models`:
the answer `401` means the service is reachable. A timeout means you need the VPN. Everything except OpenCode also works
offline once the setup is complete.

## 4. Installation

```bash
git clone https://github.com/geometry-potsdam/atiyah-singer-index-theorem.git
cd atiyah-singer-index-theorem
./setup.sh
./start.sh
```

On Windows, run the same commands in PowerShell with `.\setup.ps1` and `.\start.ps1`.

`setup.sh` builds the container image, asks for your API key, downloads the precompiled Mathlib
files and builds the project. The first run takes some time (roughly 15–45 minutes, depending
on your internet connection); later runs are much faster.

## 5. Daily workflow

| Task | Command (on your computer, in the repository folder) |
| --- | --- |
| Start working (opens a shell inside the container) | `./start.sh` |
| Open a second shell | run `./start.sh` again in another terminal |
| Leave a shell | `exit` (the container keeps running) |
| Stop the environment | `./stop.sh` |

The repository folder on your computer is shared with the container (as `/workspace`), so you
can also edit files with your usual editor. Your files, the Lean and Mathlib build files and the
OpenCode history are kept when you stop the environment, restart your computer or update.

## 6. Working with OpenCode

Inside the container shell, run `opencode` to start the agent in the terminal. Alternatively, open
**http://localhost:4096** in your browser. The user name is `opencode`; `./start.sh` prints
the password. Both interfaces share the same sessions.

- Describe the task in plain language, e.g. *"Formalise Lemma 2.3 from the Blueprint and check
  it with `lake build`."* The agent can read and edit files, run `lake build` and fix errors.
- The agent follows the project rules in [`AGENTS.md`](AGENTS.md). It asks before running
  Git commands that change history or branches, such as commit or merge.
- The default model is Claude Sonnet 5.5 via the university. Use `/models` in OpenCode to switch
  to another of the configured university models.
- **Always review the agent's changes** (e.g. with `git diff`) before you commit them. You are
  responsible for the mathematical content.

## 7. Compiling Lean files and verifying proofs

Inside the container:

```bash
lake build                                      # check the whole project
lake env lean AtiyahSingerIndexTheorem/Foo.lean # check one file
lake exe mk_all                                 # update AtiyahSingerIndexTheorem.lean after adding files
```

A proof is complete only if `lake build` reports no errors and no `declaration uses 'sorry'`
warnings for it. To see which axioms a theorem depends on, add `#print axioms MyTheorem` to a
file. Only `propext`, `Classical.choice` and `Quot.sound` should appear.

If you prefer an interactive editor with live Lean feedback, install
[VS Code](https://code.visualstudio.com/) with the *Dev Containers* and *Lean 4* extensions and
attach to the running `asi-dev` container (folder `/workspace`). This is optional and not tested.

## 8. Building and viewing the Blueprint

The Blueprint is a [Verso Blueprint](https://github.com/leanprover/verso-blueprint): its chapters
are Lean files in `Blueprint/Chapters/`. Inside the container:

```bash
lake exe vbp build       # build the website (_out/site/html-multi/); checks every Lean link
serve-blueprint          # show the website at http://localhost:8000 (Ctrl+C to stop)
lake exe vbp check       # report unresolved references and missing declarations
```

The first build compiles Verso and takes a few minutes. `serve-homepage` shows the project home
page at http://localhost:4000.

## 9. Branches and pull requests

Never work directly on `main`. Inside the container:

```bash
git switch main && git pull           # start from the latest version
git switch -c my-topic                # create a feature branch, e.g. "dirac-operator-basics"
# ... work, then check: lake build && lake exe vbp build
git add -A && git commit -m "Formalise the definition of a Dirac bundle"
```

The container has no access to your GitHub credentials. **Push from a terminal on your own
computer**, outside the container, in the repository folder:

```bash
git push -u origin my-topic
```

Then open the link that Git prints (or go to the repository on GitHub) and click **Create pull
request**. Describe what you formalised and what is still missing (e.g. remaining `sorry`s).

If `git pull` inside the container asks for credentials, run it on your own computer instead.

## 10. Updating the development environment

```bash
git switch main && git pull
./setup.sh
```

This rebuilds the image with the current versions and recreates the container. Your files,
caches and OpenCode history are kept. Run it whenever the maintainers announce an update or
when `lean-toolchain` changes.

## 11. Troubleshooting

| Problem | Solution |
| --- | --- |
| `Podman is installed but not working` | macOS/Windows: start the machine with `podman machine start` or in Podman Desktop. |
| `Podman must run rootless` | Do not use `sudo`. On macOS/Windows: `podman machine set --rootful=false`, then restart the machine. |
| A port (4096, 8000, 4000) is already in use | Choose others, e.g. `DEVENV_OPENCODE_PORT=4097 ./setup.sh` (also set the variable for `./start.sh`). |
| OpenCode reports errors or does not answer | Check network/VPN (section 3); renew the key with `./setup.sh --api-key`. Server log: `~/.local/state/devenv/opencode-server.log` inside the container. |
| Web interface asks for a password | User name `opencode`; `./start.sh` prints the password. |
| `lake build` recompiles all of Mathlib | Interrupt it with Ctrl+C, run `lake exe cache get`, then `lake build` again. |
| `Permission denied` on files in `/workspace` | On Fedora and other SELinux systems, recreate the container with `./setup.sh`. |
| LaTeX complains about a missing package | Tell the maintainers, who can add it to `container/Containerfile`. |
| Something is badly broken | Delete only the cached build data and start fresh (your files are not affected): `./stop.sh`, then `podman rm asi-dev && podman volume rm asi-dev-lake asi-dev-home`, then `./setup.sh`. Removing `asi-dev-home` also deletes the OpenCode history. |

**Complete removal:** `podman rm -f asi-dev`, `podman volume rm asi-dev-lake asi-dev-home`,
`podman secret rm uni-potsdam-api-key` and `podman rmi localhost/asi-dev:latest`.

## 12. For maintainers

- Environment files: `container/` (Containerfile, OpenCode configuration, entrypoint,
  helper commands) and `setup.sh`/`start.sh`/`stop.sh` with their PowerShell counterparts.
- Versions: Lean comes from `lean-toolchain`; Mathlib from `lake-manifest.json`; OpenCode and
  Lean Blueprint are pinned via `ARG`s in `container/Containerfile`; Jekyll gems come from
  `home_page/Gemfile.lock`.
- The OpenCode configuration (`container/opencode.json`) is baked into the image, read-only
  for agents, and project-level OpenCode configuration files are disabled on purpose.

## 13. Where to start

Please write all text in British English.

The [Blueprint](https://geometry-potsdam.github.io/atiyah-singer-index-theorem/blueprint/) is the
plan of the project. Its
[dependency graph](https://geometry-potsdam.github.io/atiyah-singer-index-theorem/blueprint/Dependency-Graph/)
and the [progress summary](https://geometry-potsdam.github.io/atiyah-singer-index-theorem/blueprint/Blueprint-Summary/)
show what is formalised and which items are ready to be formalised.

Before starting larger work, please open an issue or get in touch, so that work is not duplicated.
In particular, Rudolf Zeidler's Lean library `IndexTheory/` already formalises much of the
K-theoretic part (see the progress summary); build on it rather than re-formalising these results.

## 14. Conventions for Lean code

- Put new Lean files under `AtiyahSingerIndexTheorem/` and import every new file in
  `AtiyahSingerIndexTheorem.lean`. The library `IndexTheory/` is Rudolf Zeidler's imported
  formalisation; changes to it (for instance completing a partially formalised item) are welcome,
  but keep its module structure, its declaration names and the attribution in its file headers,
  and record them in `IndexTheory/README.md`.
- Follow the Mathlib style and naming conventions. Material that belongs in Mathlib goes under
  `AtiyahSingerIndexTheorem/Mathlib/`.
- Give each main declaration a docstring naming the Blueprint label it formalises.
- When a Blueprint item is formalised, record it in
  `scripts/vault_to_verso/data/zeidler_lean_status.json` (`complete`, `partial` or `related`, with
  the declarations and a comment), regenerate the Blueprint and run `lake exe vbp build`. A
  `complete` item is linked to its declarations with `(lean := "…")`; Verso Blueprint then computes
  its status from the Lean code (a `sorry` shows it as incomplete) and fails if a declaration does
  not exist.
- `lake build` must succeed without `sorry` in finished declarations, and
  `lake env lean -DmaxSynthPendingDepth=3 scripts/CheckAxioms.lean` must report no declaration
  of `IndexTheory` with further axioms.

## 15. Conventions for the Blueprint

- The chapters in `Blueprint/Chapters/` and the top-level document `Blueprint/Document.lean` are
  generated from Rudolf Zeidler's vault by `scripts/vault_to_verso/convert.py` and must not be
  edited by hand while the vault is the primary source; mathematical corrections should be made
  in the vault (or reported), and the files regenerated. See
  [`scripts/vault_to_verso/README.md`](scripts/vault_to_verso/README.md).
- Each Blueprint item is labelled by its vault note name. Dependencies (`uses`) are exactly the
  `depends_on` lists of the vault; other cross-references are links only (`bpref`).
- Do not add copies of publications (PDFs, scans, source files) to the repository; the
  bibliography (in the generator) gives a DOI, arXiv or publisher link.
- Check that `lake exe vbp build` succeeds and `lake exe vbp check` reports no errors.
