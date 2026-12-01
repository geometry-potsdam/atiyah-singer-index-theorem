# Development Environment – Handoff and Reference

Project: formalisation of the Atiyah–Singer index theorem in Lean 4
(`https://github.com/geometry-potsdam/atiyah-singer-index-theorem`).
Document status: 1 December 2026, describing commit `a1297aa` on branch
`feature/development-environment`.

> **Availability:** the development environment is **not yet on `main`**. On 1 December 2026,
> `origin/main` is at `1444f64` and contains none of the environment files (`setup.sh`,
> `container/`, …). The branch `feature/development-environment` has **not yet been pushed** to
> GitHub either; it exists only in the maintainers' local repository. Until it is pushed and
> merged, a colleague cannot obtain the environment from GitHub. Once the branch is pushed, use
> `git clone -b feature/development-environment …` (or `git switch feature/development-environment`
> in an existing clone). Once it is merged, use `main` and update this note.

This document is self-contained. It is written for two readers:

- **colleagues** who want to install, use, maintain or repair the development environment
  without help;
- **AI assistants** that are given this file (and nothing else) to help a colleague with a
  problem. Section 15 is addressed to them directly.

The short beginner guide for contributors is `CONTRIBUTING.md`; the rules for coding agents are in
`AGENTS.md`. This document is the complete technical reference behind both.

---

## Contents

1. Purpose and architecture
2. Prerequisites
3. Installation (Linux, macOS, Windows)
4. Daily workflow
5. VS Code integration
6. AI configuration (OpenCode and the University of Potsdam API)
7. Technical reference
8. Git workflow
9. Maintenance
10. Troubleshooting
11. Validation status
12. Known issues and outstanding tasks
13. Removing the environment
14. Glossary
15. Guidance for AI assistants

---

## 1. Purpose and architecture

### 1.1 Purpose

The project's contributors are mathematicians, many without experience of Lean, containers or
AI agents. The environment gives every contributor the same, complete toolchain with three
commands (`./setup.sh`, `./start.sh`, `./stop.sh`; PowerShell equivalents on Windows), without
installing Lean, LaTeX, Python or Ruby on their own computer.

It is independent of any particular host or institution-internal infrastructure. It needs only
rootless Podman, Git, internet access, and (for the AI agent) a personal University of Potsdam
API key.

### 1.2 Components

| Component | Responsibility |
| --- | --- |
| **Host scripts** `setup.sh`, `start.sh`, `stop.sh` (+ `.ps1`) | Build the image, store the API key, create/start/stop the container, open shells. |
| **Shared script libraries** `container/lib.sh`, `container/lib.ps1` | Names, ports, `podman create` arguments, helper functions. The two files must be kept in sync. |
| **Container image** `localhost/asi-dev:latest` (from `container/Containerfile`) | Ubuntu 26.04 with Git, elan/Lean, Python + Lean Blueprint, TeX Live subset, Graphviz, Ruby + Jekyll gems, OpenCode. |
| **Container** `asi-dev` | Long-running, unprivileged container. Main process: `entrypoint.sh`, which supervises the OpenCode server. |
| **Bind mount** host repository → `/workspace` | The project files. They live on the host, so removing the container or volumes does not delete them (processes inside the container, including the agent, can still change them). |
| **Volume** `asi-dev-lake` → `/workspace/.lake` | Mathlib and other Lake dependencies and all build outputs (≈ 7.4 GB). |
| **Volume** `asi-dev-home` → `/home/lean` | Mathlib download cache, OpenCode database (sessions), web password, logs, shell history. |
| **Podman secret** `uni-potsdam-api-key` → `/run/secrets/uni-potsdam-api-key` | The contributor's personal API key, read only by OpenCode. |
| **OpenCode server** (port 4096) | AI coding agent; serves both the browser interface and terminal clients. |
| **University of Potsdam API** `https://llm.ki.k8s.rz.uni-potsdam.de/v1` | OpenAI-compatible endpoint used by OpenCode. |
| **Helper commands** `serve-blueprint`, `serve-homepage` | Serve the Blueprint website (port 8000) and Jekyll home page (port 4000). |

### 1.3 How the components interact

```
 Host computer (rootless Podman)                     Container "asi-dev" (user lean, UID 1000)
 ─────────────────────────────────                   ─────────────────────────────────────────────
 repository folder  ───────── bind mount ─────────▶  /workspace            (Lean, Blueprint, home page)
 volume asi-dev-lake ─────────────────────────────▶  /workspace/.lake      (Mathlib + build outputs)
 volume asi-dev-home ─────────────────────────────▶  /home/lean            (caches, OpenCode data)
 secret uni-potsdam-api-key ──────────────────────▶  /run/secrets/uni-potsdam-api-key (read-only)

 browser ─ http://localhost:4096 ─┐                  entrypoint.sh
 browser ─ http://localhost:8000 ─┼─ 127.0.0.1 only ─▶  └─ opencode serve :4096 ──HTTPS──▶ University API
 browser ─ http://localhost:4000 ─┘                  serve-blueprint :8000   (started by hand)
                                                     serve-homepage  :4000   (started by hand)
 ./start.sh ── podman exec -it … bash --login ─────▶ interactive shell; `opencode` = client of :4096
```

Key design decisions:

- **Rootless and unprivileged.** No `--privileged`, no added capabilities, no `sudo`. The host user
  is mapped onto UID/GID 1000 (`lean`) with `--userns keep-id:uid=1000,gid=1000`, so files created in
  `/workspace` belong to the contributor on the host.
- **Code on the host, heavy data in volumes.** Mathlib's build files are platform-specific and very
  numerous; keeping them in a volume avoids slow bind mounts on macOS/Windows and avoids conflicts
  with any Lean installation on the host.
- **The image contains tools, not project state.** Mathlib is downloaded into the volume by
  `setup.sh` (`lake exe cache get`), not baked into the image.
- **One OpenCode server per container.** Browser and terminal clients share sessions.
- **OpenCode configuration is part of the image** (`/opt/devenv/opencode.json`, root-owned), and
  project-level OpenCode configuration is disabled, so an agent cannot loosen its own permissions
  by writing a config file into the repository (see Section 6.3 for the limits of this).
- **No Git credentials in the container.** The scripts pass no SSH keys, tokens or credential
  helpers into the container, so a push from inside normally fails; pushing is meant to happen on
  the host. This is a safeguard, not a guarantee (Section 6.3).

---

## 2. Prerequisites

| Requirement | Details |
| --- | --- |
| **Podman** | Version 4.4 or later recommended (`--userns keep-id:uid=…,gid=…` needs ≥ 4.3; `podman build --pull=newer` and `podman secret` are used). Must run **rootless**. On macOS and Windows Podman runs in a virtual machine (“Podman machine”). |
| **Git** | Any recent version, on the host. Needed to clone, and to push (Section 8). |
| **Disk space** | About 20 GB free: image (several GB, mainly TeX Live), `asi-dev-lake` (≈ 7.4 GB measured), caches. |
| **Memory** | 8 GB RAM or more recommended. On macOS/Windows give the Podman machine at least 8 GB. |
| **Internet** | Needed during setup (Ubuntu packages, PyPI, RubyGems, npm registry, GitHub, Mathlib cache) and for the AI agent. Day-to-day Lean work works offline. |
| **University API key** | Personal key for the University of Potsdam AI service (Section 6.4). Required by `setup.sh`. How to apply for one is **not yet documented** (Section 12). |
| **University network / VPN** | Whether the API is reachable from outside the university network has **not been verified**. If it is not, connect to the university VPN. Check with the command in Section 6.5. |
| **VS Code** | Optional. Needed only for interactive Lean editing with the InfoView (Section 5). |

---

## 3. Installation

The installation workflow is the same on every platform:

```bash
git clone https://github.com/geometry-potsdam/atiyah-singer-index-theorem.git
cd atiyah-singer-index-theorem
./setup.sh          # Windows: .\setup.ps1
./start.sh          # Windows: .\start.ps1
```

Until the environment is merged into `main`, clone with `-b feature/development-environment`
instead (see the availability note at the top; the branch must first be pushed to GitHub).

`setup.sh` will:

1. check that Podman is installed, working and rootless;
2. remove an existing `asi-dev` container (volumes are kept);
3. ask for the API key if no secret `uni-potsdam-api-key` exists (or if `--api-key` is given),
   test it against `…/v1/models` (200 = valid, 401/403 = rejected and setup stops, anything else =
   warning “are you on the university network or VPN?”, key stored anyway) and store it as a
   Podman secret;
4. build the image (`podman build --pull=newer --tag localhost/asi-dev:latest --file
   container/Containerfile .`);
5. create and start the container;
6. run `lake exe cache get && lake build` inside it;
7. print the access URLs and the OpenCode web password.

The first run takes a long time (image build plus a multi-gigabyte Mathlib download); later runs
reuse the Podman build cache and the volumes.

> **Use a normal clone.** Git *worktrees* do not work: their `.git` file points to a path on the
> host that does not exist inside the container (Section 12).

### 3.1 Linux (from a fresh machine)

Tested status: **tested on one Linux x86-64 host with rootless Podman** (image build, setup, start,
stop, Lean, Blueprint, OpenCode, complete removal; Section 11). Persistence across container
recreation, Jekyll serving and VS Code have not been verified. Fedora/SELinux and other
distributions have not been tested specifically.

1. Install Podman and Git:
   - Ubuntu 24.04 or later / Debian 13: `sudo apt update && sudo apt install podman git`
   - Fedora: `sudo dnf install podman git`
2. Check the version and rootless mode:
   ```bash
   podman --version
   podman info --format '{{.Host.Security.Rootless}}'   # must print: true
   grep "^$USER:" /etc/subuid /etc/subgid               # must show a range for your user
   ```
   If the last command prints nothing, add a range and migrate:
   `sudo usermod --add-subuids 100000-165535 --add-subgids 100000-165535 "$USER"` then
   `podman system migrate`.
3. Test: `podman run --rm docker.io/library/hello-world`.
4. Clone and run `./setup.sh`, then `./start.sh` (see above).

On SELinux systems (Fedora, RHEL) the scripts add `:Z` to the bind mount, which relabels the
repository folder for container use. Do not place the repository directly in your home directory
root or in a system directory; use a dedicated folder such as `~/src/atiyah-singer-index-theorem`.

### 3.2 macOS (from a fresh machine)

Tested status: **not tested (unverified)**.

1. Install the command-line developer tools (provides Git): `xcode-select --install`.
2. Install Podman, either [Podman Desktop](https://podman-desktop.io/) or Homebrew
   (`brew install podman`; install Homebrew first from <https://brew.sh> if needed).
3. Create and start the Podman machine once (it is rootless by default):
   ```bash
   podman machine init --cpus 4 --memory 8192 --disk-size 60
   podman machine start
   podman info --format '{{.Host.Security.Rootless}}'   # must print: true
   ```
   After a reboot, run `podman machine start` again (or start it from Podman Desktop).
4. Clone the repository below your home folder (`/Users/<name>/…`, which the Podman machine shares
   by default), then run `./setup.sh` and `./start.sh`.

Apple silicon Macs build an `arm64` image. OpenCode is downloaded in its `arm64` variant; some Ruby
gems that are precompiled for x86-64 in `Gemfile.lock` are compiled from source (Section 7.9).

### 3.3 Windows 10/11 (from a fresh machine)

Tested status: **not tested (unverified)**. The PowerShell scripts have not been run anywhere yet.

1. Install WSL 2 (administrator PowerShell): `wsl --install`, then reboot.
2. Install Git for Windows (<https://git-scm.com/download/win>, or `winget install Git.Git`).
3. Install [Podman Desktop](https://podman-desktop.io/) and let it create and start a Podman
   machine (rootless, WSL backend). Check in PowerShell:
   ```powershell
   podman info --format '{{.Host.Security.Rootless}}'   # must print: true
   ```
4. In PowerShell:
   ```powershell
   git clone https://github.com/geometry-potsdam/atiyah-singer-index-theorem.git
   cd atiyah-singer-index-theorem
   .\setup.ps1
   .\start.ps1
   ```
   If scripts are blocked, run once: `Set-ExecutionPolicy -Scope CurrentUser RemoteSigned`.

The repository's `.gitattributes` (`* text=auto eol=lf`) keeps Unix line endings even with Git for
Windows' default `core.autocrlf=true`; this matters because shell scripts are copied into the image.

Alternative (also untested): install Ubuntu in WSL, install Podman inside it, clone the repository
inside the WSL file system and follow the Linux instructions with the `.sh` scripts.

---

## 4. Daily workflow

### 4.1 Starting, stopping, shells

| Action | Linux/macOS | Windows |
| --- | --- | --- |
| Start or resume, open a shell | `./start.sh` | `.\start.ps1` |
| Second shell | run `./start.sh` again in another terminal | same |
| Leave a shell (container keeps running) | `exit` | `exit` |
| Stop the container | `./stop.sh` | `.\stop.ps1` |
| Update / recreate | `./setup.sh` | `.\setup.ps1` |
| Replace the API key | `./setup.sh --api-key` | `.\setup.ps1 -ApiKey` |

`start.sh` starts the container if needed, waits until the entrypoint has created the web
password, prints the URLs and password, and opens a login shell (`bash --login`) in `/workspace`.
The login shell prints a short command overview. The prompt is `[asi-dev] /workspace $`.

`stop.sh` runs `podman stop --time 20 asi-dev`. Nothing is deleted.

### 4.2 Lean and Mathlib

Inside the container (directory `/workspace`):

```bash
lake build                                       # build and check the whole library
lake env lean AtiyahSingerIndexTheorem/Foo.lean  # check a single file
lake exe mk_all                                  # regenerate AtiyahSingerIndexTheorem.lean
lake exe mk_all --check                          # what CI checks
lake exe cache get                               # (re)download prebuilt Mathlib files
```

- Toolchain: `leanprover/lean4:v4.36.0` (from `lean-toolchain`), installed in the image at
  `/opt/elan`. Lake options from `lakefile.toml`: `autoImplicit = false`,
  `relaxedAutoImplicit = false`, `pp.unicode.fun = true`.
- Dependencies (from `lakefile.toml` / `lake-manifest.json`): `mathlib` at tag `v4.36.0`
  (commit `fc4f59e5…`), `checkdecls` (commit `3d425859…`), and Mathlib's own dependencies.
- New Lean files must be imported in `AtiyahSingerIndexTheorem.lean`; `lake exe mk_all` does this.
- A proof is complete only if `lake build` succeeds without `declaration uses 'sorry'` warnings.
  `#print axioms TheoremName` should show only `propext`, `Classical.choice`, `Quot.sound`.
- If `lake build` starts compiling thousands of Mathlib files, stop it (Ctrl+C) and run
  `lake exe cache get` first.
- Search Mathlib: `grep -rn "pattern" .lake/packages/mathlib/Mathlib`.

### 4.3 OpenCode (AI coding agent)

- **Terminal:** `opencode` in a container shell opens the terminal interface attached to the
  container's server. `opencode run "task description"` runs a single task non-interactively.
- **Browser:** <http://localhost:4096>; user name `opencode`, password printed by `start.sh`.
- Browser and terminal show the same sessions; history is kept in the `asi-dev-home` volume.
- The default model is Claude Sonnet 5.5; other configured models can be chosen in OpenCode's model
  selector (Section 6.2).
- The agent may edit files and run shell commands without asking. It is configured to ask before
  Git commands that change history, branches or remotes, before recursive `rm`, before `lake update`,
  and before accessing anything outside `/workspace`. These prompts rely on matching command patterns
  and can be bypassed (Section 6.3). Whether they appear as configured inside the container has not
  been verified.
- Always review changes with `git diff` before committing.

The `opencode` shell function that attaches to the shared server is defined in
`/etc/profile.d/zz-devenv.sh`, i.e. only in **login shells** (as opened by `start.sh`). In other
shells, use `opencode --server http://127.0.0.1:4096` with `OPENCODE_PASSWORD` set.

### 4.4 Blueprint

Sources: `blueprint/src/` (`content.tex` is the content shared by both versions, `web.tex` and
`print.tex` the two preambles, `macros/` the macros, `plastex.cfg` and `latexmkrc` the build
configuration; the PDF is built with XeLaTeX via `latexmk`).

```bash
leanblueprint pdf          # → blueprint/print/print.pdf
leanblueprint web          # → blueprint/web/
lake build && leanblueprint checkdecls   # checks every \lean{…} name (runs lake exe checkdecls)
leanblueprint all          # pdf + web + checkdecls
serve-blueprint            # http://localhost:8000 (builds the web version first if missing)
```

`serve-blueprint` runs `python3 -m http.server 8000 --bind 0.0.0.0 --directory blueprint/web`
inside the container; the host port is bound to 127.0.0.1 only. Stop it with Ctrl+C.

Status: `leanblueprint pdf`, `web` and `checkdecls` **succeeded in the container** with the current
placeholder Blueprint. A larger Blueprint may need more LaTeX packages.

**Missing packages observed:** during the Blueprint build, `ghostscript` and `dvisvgm` were reported
as missing. Neither is in the Containerfile's APT list. The placeholder Blueprint still built
successfully. plasTeX normally uses these programs to turn LaTeX-drawn pictures (for example TikZ)
into images for the web version. Blueprints containing such pictures are therefore expected to fail
or to render without those pictures until both Ubuntu packages are added (Section 12.3).

### 4.5 Jekyll home page

Status: **not tested (unverified)**. The gems were installed during the successful image build, but
`serve-homepage` has not been run.

```bash
serve-homepage             # http://localhost:4000
```

This runs `bundle exec jekyll serve --host 0.0.0.0 --port 4000 --source /workspace/home_page
--destination ~/.cache/homepage-site`, using the gems installed in the image
(`BUNDLE_GEMFILE=/opt/devenv/home_page/Gemfile`). The generated site is written outside the
repository. The theme is loaded with `jekyll-remote-theme`, so serving needs internet access;
`jekyll-github-metadata` may print warnings about missing GitHub authentication. Links to the
Blueprint and API documentation are only populated in CI (the docgen action copies them into the
site), so they do not work locally.

---

## 5. VS Code integration

Status: **not tested (unverified).** The following is the intended procedure.

The container already contains everything the Lean extension needs (`lake`, `lean` on `PATH`, and
the Mathlib build files in `/workspace/.lake`). VS Code runs on the host and attaches to the running
container; its server component is installed into `/home/lean/.vscode-server` and therefore persists
in the `asi-dev-home` volume.

1. Install [VS Code](https://code.visualstudio.com/) on the host and the extension
   **Dev Containers** (`ms-vscode-remote.remote-containers`).
2. Tell it to use Podman: in the VS Code settings set `"dev.containers.dockerPath": "podman"`.
3. Start the environment (`./start.sh`, or `podman start asi-dev`).
4. Command palette (Ctrl/Cmd+Shift+P) → **Dev Containers: Attach to Running Container…** →
   `asi-dev`. In the new window choose **File → Open Folder…** → `/workspace`.
5. Install the **Lean 4** extension (`leanprover.lean4`) *in the container* (VS Code offers this;
   the repository's `.vscode/extensions.json` recommends it).
6. Open a `.lean` file. The Lean server (`lake serve`) starts automatically. The **InfoView** opens
   beside the editor; otherwise use the command **Lean 4: Infoview: Toggle Infoview**
   (default shortcut Ctrl+Shift+Enter). Place the cursor inside a proof to see the goals.

The project's `.vscode/settings.json` sets 2-space indentation, a 100-character ruler, LF line
endings and LaTeX Workshop build tools.

Do not use a Lean installation on the host for this repository at the same time: on the host,
`.lake` is only an empty mount-point folder, so a host `lake build` would download and build
everything again, separately from the container.

---

## 6. AI configuration

### 6.1 Endpoint and provider

| Setting | Value |
| --- | --- |
| API base URL | `https://llm.ki.k8s.rz.uni-potsdam.de/v1` (OpenAI-compatible) |
| OpenCode version | 2.0.16 (V2 configuration syntax) |
| Configuration file in the image | `/opt/devenv/opencode.json` (source: `container/opencode.json`), selected with `OPENCODE_CONFIG` |
| OpenCode provider ID | `uni-potsdam` (package `@opencode/ai/providers/openai-compatible`) |
| API key reference | `"apiKey": "{file:/run/secrets/uni-potsdam-api-key}"` |
| Default model | `uni-potsdam/claude-sonnet-5-5` |

Relevant environment variables (set in the image): `OPENCODE_CONFIG=/opt/devenv/opencode.json`,
`OPENCODE_DISABLE_PROJECT_CONFIG=1` (ignore `opencode.json`/`.opencode/` in the repository; the
repository's `AGENTS.md` **is** still loaded – verified),
`OPENCODE_DISABLE_AUTOUPDATE=1`. The configuration also sets `"share": "disabled"` and
`"update": "disable"`.

### 6.2 Models

| OpenCode model ID | Upstream model ID | Status |
| --- | --- | --- |
| `uni-potsdam/claude-sonnet-5-5` (default) | `microsoft/claude-sonnet-5-5` | Listed by the API; tested in the container with interactive OpenCode and a small Lean formalisation task |
| `uni-potsdam/claude-opus-5-5` | `microsoft/claude-opus-5-5` | Listed by the API; not tested with OpenCode |
| `uni-potsdam/claude-haiku-5-5` | `microsoft/claude-haiku-5-5` | Listed by the API; not tested with OpenCode |
| `uni-potsdam/gpt-5.6-sol` | `microsoft/gpt-5.6-sol` | Listed by the API; not tested with OpenCode |

“Listed” refers to `GET /v1/models` on 30 November 2026. The university may add or withdraw
models at any time. To see the current list (inside the container, without printing the key):

```bash
printf 'Authorization: Bearer %s\n' "$(cat /run/secrets/uni-potsdam-api-key)" \
  | curl -s -H @- https://llm.ki.k8s.rz.uni-potsdam.de/v1/models \
  | python3 -c 'import json,sys; [print(m["id"]) for m in json.load(sys.stdin)["data"]]'
```

To add a model, add an entry under `providers.uni-potsdam.models` in `container/opencode.json`
and rebuild (`./setup.sh`).

### 6.3 Security restrictions

- **Provider policy:** `policies` deny `provider.use` for `*` and allow only `uni-potsdam`. This
  stops OpenCode from sending prompts to another configured AI provider. It does not restrict
  network access in general: the container has normal internet access, and a shell command run by
  the agent (for example `curl`) can reach any host.
- **Permissions** (`permissions`, last matching rule wins):
  - `edit *` and `shell *`: allow;
  - **ask** for `git commit`, `git push`, `git merge`, `git rebase`, `git reset`, `git checkout`,
    `git switch`, `git restore`, `git clean`, `git stash`, `git tag`, `git branch` (except
    `git branch --show-current`, allowed), `git remote`, `rm -r`, `rm -rf`, `lake update`;
  - **ask** for any access outside the project directory (`external_directory`).
- These rules are pattern-based safeguards, **not a sandbox**. They match the command text that
  OpenCode is about to run. The same effect can be reached without matching a pattern, for example
  `sh -c 'git commit …'`, a script file, `find … -delete`, or editing files under `.git/`. Whether
  the prompts appear as configured inside the container has not been verified.
- **What actually limits the agent**, and where each safeguard stops:
  - *Container boundary.* The agent runs as the unprivileged user `lean` in a rootless container. It
    cannot see the rest of the host file system. It **can** change or delete anything in
    `/workspace` (the host repository, including `.git/`) and in the two volumes.
  - *No Git credentials.* The scripts pass no SSH keys, tokens or credential helpers into the
    container, so a push to GitHub from inside normally fails. This stops being true if a
    contributor stores credentials inside the container (for example a token in `~/.gitconfig` or a
    credential helper in `asi-dev-home`). It also stops being true if a remote is reachable without
    authentication. The agent can still create local commits, branches and tags, rewrite local
    history, and write Git hooks or configuration in `/workspace/.git`. Hooks and configuration
    there are also used when Git runs **on the host**, so check `.git/hooks/` and `.git/config` if
    in doubt before pushing from the host.
  - *Read-only configuration.* `/opt/devenv/opencode.json` is owned by root, and the agent cannot
    edit it. Project-level OpenCode configuration is disabled. The agent could still start a
    separate `opencode` process with other settings through the shell.
  - *Instructions.* `AGENTS.md` tells agents not to commit, push or merge without approval. Models
    usually follow it, but this is not enforced.
  - *Human review.* Review every diff and `git log` before pushing. This is the safeguard that
    remains when the others fail.
- The API key file is readable by the user `lean`, so the agent's shell commands can read it too.
  OpenCode asks before external-directory access, but a shell command can bypass that prompt.
  Treat the key as exposed to the agent.
- The web interface is protected by HTTP basic authentication (user `opencode`, random 32-character
  password generated on first start, stored in `/home/lean/.config/devenv/opencode-web-password`
  with mode 0600). The static page loads without a password; all API calls require it. All
  published ports are bound to `127.0.0.1`.

### 6.4 API key management

- Each contributor uses their **own** key. It is never stored in the repository, the image, a
  configuration file or an environment variable.
- `setup.sh` reads it with hidden input and runs `printf '%s' "$key" | podman secret create
  uni-potsdam-api-key -` (no trailing newline; the key never appears on a command line).
  `setup.ps1` writes it to a temporary file without newline, creates the secret from that file and
  deletes the file immediately.
- The secret is mounted into the container as a file: `/run/secrets/uni-potsdam-api-key`,
  owner 1000:1000, mode 0400.
- Storage on the host: Podman's default `file` secret driver keeps the value unencrypted in the
  user's Podman storage (`~/.local/share/containers/storage/secrets/`), readable only by that user –
  equivalent to a private key file with mode 0600.
- Replace: `./setup.sh --api-key` (the container is recreated because a secret cannot be replaced
  while a container uses it). Remove: `podman rm -f asi-dev && podman secret rm uni-potsdam-api-key`.
- The secret name can be changed with `DEVENV_API_KEY_SECRET` (rarely needed). The name is shared by
  all clones of the repository on the same computer.

### 6.5 Network check

From the host or the container:

```bash
curl -s -o /dev/null -w '%{http_code}\n' https://llm.ki.k8s.rz.uni-potsdam.de/v1/models
```

`401` = reachable (no key sent); `000` or a timeout = not reachable (VPN, proxy or outage).

---

## 7. Technical reference

### 7.1 Directory structure (environment-related files)

```
setup.sh, start.sh, stop.sh          host scripts (Linux/macOS)
setup.ps1, start.ps1, stop.ps1       host scripts (Windows PowerShell)
.containerignore                     whitelist of the build context
.gitattributes                       forces LF line endings
AGENTS.md                            rules for coding agents (loaded by OpenCode)
CONTRIBUTING.md                      beginner guide
container/
  Containerfile                      image definition
  opencode.json                      OpenCode configuration (→ /opt/devenv/opencode.json)
  entrypoint.sh                      container main process (→ /opt/devenv/bin/)
  profile.sh                         login-shell settings (→ /etc/profile.d/zz-devenv.sh)
  bin/serve-blueprint                helper (→ /opt/devenv/bin/)
  bin/serve-homepage                 helper (→ /opt/devenv/bin/)
  lib.sh, lib.ps1                    shared host-script logic (not copied into the image)
  HANDOFF.md                         this document
```

Project files used by the environment: `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`,
`AtiyahSingerIndexTheorem/`, `AtiyahSingerIndexTheorem.lean`, `blueprint/`, `home_page/`
(`Gemfile`, `Gemfile.lock`, `_config.yml`), `.github/workflows/` (CI, the reference for versions).

### 7.2 Containerfile summary

| Step | Content |
| --- | --- |
| Base | `docker.io/library/ubuntu:26.04` (tag, not digest; `--pull=newer` fetches updates) |
| Build args | `OPENCODE_VERSION=2.0.16`, `LEANBLUEPRINT_VERSION=0.0.20`, `TARGETARCH` |
| APT packages | `bash-completion build-essential ca-certificates curl git less nano openssh-client procps unzip vim-tiny xz-utils zstd graphviz libgraphviz-dev pkg-config python3 python3-dev python3-venv ruby ruby-dev ruby-bundler libffi-dev libssl-dev zlib1g-dev latexmk fonts-lmodern texlive-xetex texlive-latex-recommended texlive-latex-extra texlive-fonts-recommended texlive-science texlive-pictures texlive-bibtex-extra biber` |
| User | Removes any existing UID/GID 1000 entry, creates `lean` (1000:1000), creates `/workspace/.lake` owned by `lean` |
| Python | venv `/opt/venv`; `pip install pygraphviz leanblueprint==0.0.20` |
| Ruby | copies `home_page/Gemfile` and `Gemfile.lock` to `/opt/devenv/home_page/`, `bundle install --jobs 4` (system-wide gems); `BUNDLE_GEMFILE=/opt/devenv/home_page/Gemfile` |
| OpenCode | downloads `@opencode/cli-linux-{x64,arm64}` 2.0.16 tarball from `registry.npmjs.org`, installs `/usr/local/bin/opencode` (no Node.js needed) |
| Config | copies `opencode.json`, `entrypoint.sh`, `bin/*`, `profile.sh`; system Git config `safe.directory=/workspace`, `init.defaultBranch=main` |
| Environment | `ELAN_HOME=/opt/elan`, `PATH=/opt/devenv/bin:/opt/elan/bin:/opt/venv/bin:…`, `OPENCODE_CONFIG`, `OPENCODE_DISABLE_PROJECT_CONFIG=1`, `OPENCODE_DISABLE_AUTOUPDATE=1`, `EDITOR=nano`, `LANG=LC_ALL=C.UTF-8`, `VIRTUAL_ENV=/opt/venv` |
| Lean | as user `lean`: `elan-init.sh` (from elan's `master` branch) with `--default-toolchain none`, then `elan toolchain install` and `elan default` with the content of `lean-toolchain` |
| Runtime | `USER lean`, `WORKDIR /workspace`, `EXPOSE 4096 8000 4000`, `ENTRYPOINT /opt/devenv/bin/entrypoint.sh` |

The build context is the repository root, but `.containerignore` admits only `container/`,
`home_page/Gemfile`, `home_page/Gemfile.lock` and `lean-toolchain`. Consequently, changes to
anything else (Lean files, Blueprint) never trigger an image rebuild.

### 7.3 Container creation (`create_container` in `container/lib.sh`)

```bash
podman create --name asi-dev --hostname asi-dev --init \
  --userns keep-id:uid=1000,gid=1000 \
  --publish 127.0.0.1:4096:4096 --publish 127.0.0.1:8000:8000 --publish 127.0.0.1:4000:4000 \
  --volume <repo>:/workspace:Z \            # ":Z" only on Linux hosts; none in lib.ps1
  --volume asi-dev-lake:/workspace/.lake \
  --volume asi-dev-home:/home/lean \
  --secret uni-potsdam-api-key,type=mount,target=uni-potsdam-api-key,uid=1000,gid=1000,mode=0400 \
  [-e GIT_AUTHOR_NAME=… -e GIT_COMMITTER_NAME=… -e GIT_AUTHOR_EMAIL=… -e GIT_COMMITTER_EMAIL=…] \
  localhost/asi-dev:latest
```

`--init` runs a minimal init process as PID 1 (signal handling, zombie reaping). The Git identity
is taken from `git config user.name` / `user.email` of the repository on the host at creation
time; it is omitted if unset.

### 7.4 Entrypoint and login shell

`entrypoint.sh` (runs as `lean`):

1. creates `~/.local/state/devenv/` and `~/.config/devenv/`;
2. generates `~/.config/devenv/opencode-web-password` if missing and exports `OPENCODE_PASSWORD`;
3. warns on stderr (visible in `podman logs asi-dev`) if `/run/secrets/uni-potsdam-api-key` is
   missing or empty;
4. runs `opencode serve --hostname 0.0.0.0 --port 4096` in a loop, restarting it 5 seconds after
   any exit; output goes to `~/.local/state/devenv/opencode-server.log`;
5. on SIGTERM/SIGINT stops the server and exits.

`/etc/profile.d/zz-devenv.sh` (login shells): exports `OPENCODE_PASSWORD`; defines the `opencode`
function (no arguments or options → `--server http://127.0.0.1:4096`; `run` → `run --server …`;
other subcommands unchanged); in interactive shells sets the prompt and prints the command overview.

### 7.5 Scripts and options

| Script | Options | Effect |
| --- | --- | --- |
| `setup.sh` | none, `--api-key`, `-h/--help` | Full (re)setup as in Section 3. Idempotent. |
| `setup.ps1` | none, `-ApiKey` | Same on Windows. |
| `start.sh` / `start.ps1` | none | Start if stopped, print access info, open `bash --login` in `/workspace`. |
| `stop.sh` / `stop.ps1` | none | `podman stop --time 20 asi-dev` if running. |

Environment variables read by all host scripts (must be set consistently for every call):

| Variable | Default | Meaning |
| --- | --- | --- |
| `DEVENV_NAME` | `asi-dev` | Container name; also prefixes image (`localhost/<name>:latest`) and volumes (`<name>-lake`, `<name>-home`). Use different names for several clones. |
| `DEVENV_API_KEY_SECRET` | `uni-potsdam-api-key` | Podman secret name. |
| `DEVENV_OPENCODE_PORT` | `4096` | Host port for OpenCode (applied at container creation, i.e. by `setup`). |
| `DEVENV_BLUEPRINT_PORT` | `8000` | Host port for the Blueprint server. |
| `DEVENV_HOMEPAGE_PORT` | `4000` | Host port for the Jekyll server. |

### 7.6 Versions

| Component | Version | Source of truth |
| --- | --- | --- |
| Base OS | Ubuntu 26.04 | `container/Containerfile` |
| Lean | `leanprover/lean4:v4.36.0` | `lean-toolchain` |
| Mathlib | `v4.36.0` (rev `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) | `lakefile.toml`, `lake-manifest.json` |
| checkdecls | rev `3d425859e73fcfbef85b9638c2a91708ef4a22d4` | `lake-manifest.json` |
| elan | latest at image build time (unpinned installer) | `container/Containerfile` |
| OpenCode | 2.0.16 | `ARG OPENCODE_VERSION` |
| Lean Blueprint | 0.0.20 (plasTeX, plastexdepgraph as resolved by pip) | `ARG LEANBLUEPRINT_VERSION` |
| pygraphviz | latest at build time | `container/Containerfile` |
| Python | Ubuntu 26.04 package (3.14 at the time of writing) | APT |
| TeX Live | Ubuntu 26.04 packages (TeX Live 2025), selected collections only | APT |
| Graphviz | Ubuntu 26.04 package | APT |
| Ruby / Bundler | Ubuntu 26.04 packages (Ruby 3.3; Bundler 2.6.7 as in `Gemfile.lock`) | APT |
| Jekyll | 3.10.0 via `github-pages` 233 | `home_page/Gemfile.lock` |

Differences from CI (`.github/workflows/blueprint.yml`, docgen-action): CI builds the Blueprint
in a full TeX Live 2025 image with an unpinned `leanblueprint`, and the home page with Ruby 3.4.
The container uses a TeX Live subset, Lean Blueprint 0.0.20 and Ruby 3.3.

### 7.7 Ports

| Container port | Host binding | Service | Authentication | Started by |
| --- | --- | --- | --- | --- |
| 4096 | `127.0.0.1:4096` | OpenCode server + web UI | HTTP basic auth, user `opencode` | entrypoint (always) |
| 8000 | `127.0.0.1:8000` | Blueprint website (`python3 -m http.server`) | none | `serve-blueprint` |
| 4000 | `127.0.0.1:4000` | Jekyll home page | none | `serve-homepage` |

### 7.8 Mount points, volumes and persistence

| Data | Container path | Storage | Survives `stop.sh` | Survives `setup.sh` (recreation) |
| --- | --- | --- | --- | --- |
| Project files, Git repository | `/workspace` | host folder (bind mount) | yes | yes |
| Mathlib + dependencies, build outputs | `/workspace/.lake` | volume `asi-dev-lake` | yes | yes |
| Mathlib download cache | `/home/lean/.cache/mathlib` | volume `asi-dev-home` | yes | yes |
| OpenCode database (sessions, settings) | `/home/lean/.local/share/opencode/` | volume `asi-dev-home` | yes | yes |
| OpenCode web password | `/home/lean/.config/devenv/opencode-web-password` | volume `asi-dev-home` | yes | yes |
| OpenCode server log | `/home/lean/.local/state/devenv/opencode-server.log` | volume `asi-dev-home` | yes | yes |
| Shell history, `~/.gitconfig`, VS Code server | `/home/lean/…` | volume `asi-dev-home` | yes | yes |
| Generated home page | `/home/lean/.cache/homepage-site` | volume `asi-dev-home` | yes | yes |
| API key | `/run/secrets/uni-potsdam-api-key` | Podman secret on host | yes | yes |
| Lean toolchain from `lean-toolchain` | `/opt/elan` | image | yes | reinstalled from the image |
| Additional toolchains elan downloads at run time | `/opt/elan` | container layer | yes | **no** (downloaded again on demand) |
| Anything else outside the mounts | – | container layer | yes | **no** |

Notes:

- The “Survives `setup.sh`” column describes the **intended** behaviour. Persistence across
  container recreation has **not been verified** yet (Section 11.3).
- `asi-dev-home` holds more than caches. It also holds the OpenCode sessions and settings, the web
  password, the container's `~/.gitconfig` and shell history, the VS Code server, and anything a
  contributor or agent saved under `/home/lean`. Removing that volume deletes all of it
  (Section 13).
- On first creation, Podman initialises an empty named volume with the content and ownership of the
  corresponding image directory (`/home/lean`, `/workspace/.lake`, both owned by `lean`). Later image
  changes to `/home/lean` do not reach an existing volume; therefore the shell configuration lives in
  `/etc/profile.d`, not in the home directory.
- On the host, `.lake/` in the repository is only the (empty) mount point; it is git-ignored.
- Generated Blueprint files (`blueprint/web/`, `blueprint/print/`) are written to the repository
  folder and are git-ignored.

### 7.9 Ruby gems with native extensions

From `home_page/Gemfile.lock` (`PLATFORMS: x86_64-linux`, `BUNDLED WITH 2.6.7`):

| Gem | Native requirement |
| --- | --- |
| `openssl` 4.0.2 | `libssl-dev` |
| `eventmachine` 1.2.7 | C++ compiler (`build-essential`), `libssl-dev` |
| `ffi` 1.17.4 | precompiled for x86-64; compiled from source on arm64 → `libffi-dev` |
| `nokogiri` 1.19.7, `prism` 2.1.0 | precompiled for x86-64; source builds use vendored libraries and `zlib1g-dev` |
| `bigdecimal`, `commonmarker`, `http_parser.rb`, `json`, `racc` | compiler only |
| `ethon`/`typhoeus` | load `libcurl` at run time (installed with `curl`) |

Because the lock file lists only `x86_64-linux`, Bundler resolves the arm64 platform during the image
build. This happens on the copy in `/opt/devenv/home_page/`, so the repository's lock file is never
modified.

---

## 8. Git workflow

### 8.1 Where to run which Git operations

| Operation | Where | Notes |
| --- | --- | --- |
| `git status`, `git diff`, `git log` | container or host | Same repository (bind mount). |
| `git switch -c <branch>`, `git add`, `git commit` | container or host | In the container, the identity comes from the host's Git config at container creation. |
| `git pull`, `git fetch` | host (always works); container only for HTTPS remotes of public repositories | The container has no SSH keys or tokens. |
| `git push` | **host** | The scripts pass no credentials into the container, so a push from inside normally fails (limits: Section 6.3). |
| Pull requests | GitHub web interface (link printed by `git push`) | |

Avoid running Git commands on the host and in the container at exactly the same time (they share
the `.git` directory; a concurrent operation fails with an `index.lock` error).

### 8.2 Standard contribution cycle

```bash
# host or container
git switch main && git pull               # pull on the host if the container cannot
git switch -c short-topic-name
# … work, with or without OpenCode …
lake build && leanblueprint all           # container
git status && git diff                    # review everything, including agent changes
git add -A && git commit -m "Describe the change"
# host
git push -u origin short-topic-name       # then open the pull request on GitHub
```

### 8.3 Avoiding accidental commits, pushes and loss of work

- Never work directly on `main`.
- OpenCode is configured to ask before commit, push, merge, rebase, reset, checkout, switch,
  restore, clean, stash, tag, branch and remote commands. `AGENTS.md` forbids committing, pushing
  or merging without explicit approval. Answer such prompts deliberately. Both are safeguards, not
  guarantees: the prompts match command patterns and can be bypassed, and `AGENTS.md` is only an
  instruction (Section 6.3).
- A push from inside the container normally fails because no credentials are passed in. Do not
  store GitHub tokens or SSH keys inside the container, or this safeguard is lost. An agent can
  still commit locally, so check `git log` and `git status` on the host before every push.
- Your files are on the host. Stopping, recreating or deleting the container, image or volumes does
  not delete the repository folder. However, anything running inside the container, including the
  agent, can modify or delete files in it. Commit and push regularly.
- Destructive commands to avoid unless you are sure: `git reset --hard`, `git clean -fd`,
  `git checkout -- <path>`, `git stash drop`.
- If the container has no Git identity (`Please tell me who you are`): set it on the host
  (`git config --global user.name "…"`, `git config --global user.email "…"`) and run `./setup.sh`,
  or set it inside the container with `git config --global …` (stored in `asi-dev-home`).

---

## 9. Maintenance

General rule: **any change to `container/`, `lean-toolchain` or `home_page/Gemfile*` requires
`./setup.sh`** on every contributor's machine, because these are baked into the image. Persistent
data (volumes, secret) is kept automatically.

| Task | Procedure |
| --- | --- |
| **Lean + Mathlib** | Set `lean-toolchain` and the `rev` of `mathlib` in `lakefile.toml` to the new matching release tag (e.g. `v4.37.0`), run `lake update` in the container, then `lake exe cache get && lake build`; fix breakages; commit `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`; contributors run `./setup.sh` (new toolchain in image, new cache). Note: `scripts/update.sh` from the template follows Mathlib's `master` toolchain, not a release tag. The `update.yml` workflow can also open update pull requests. |
| **OpenCode** | Change `ARG OPENCODE_VERSION` in `container/Containerfile`. Check the configuration against the schema `https://opencode.ai/config.json` and the release notes (V1 → V2 changed field names: `providers`, `permissions`, `shell`). Rebuild and test the API connection and a tool call. |
| **Lean Blueprint** | Change `ARG LEANBLUEPRINT_VERSION`; rebuild; run `leanblueprint all`. |
| **Jekyll gems** | In the container: `cd /workspace/home_page && BUNDLE_GEMFILE=/workspace/home_page/Gemfile bundle lock --update` (or `--update github-pages`); review native extensions of new/changed gems (Section 7.9) and add `-dev` packages to the Containerfile; rebuild. |
| **TeX packages** | Add the Ubuntu package that contains the missing `.sty` file to the APT list (search on <https://packages.ubuntu.com>, “search the contents of packages”); rebuild. |
| **Base image / security updates** | `./setup.sh` (uses `--pull=newer`). For a clean rebuild: `podman build --no-cache --pull=always --tag localhost/asi-dev:latest --file container/Containerfile .` then `./setup.sh`. |
| **Models** | Edit `providers.uni-potsdam.models` / `model` in `container/opencode.json`; rebuild. |
| **Disk clean-up** | `podman system df` (usage), `podman image prune` (old image layers), `podman system prune` (does not delete named volumes unless `--volumes` is given). |
| **Backup of persistent data** | `podman volume export asi-dev-home --output asi-dev-home.tar` (OpenCode sessions and settings, web password, in-container Git config, shell history; not tested); `asi-dev-lake` can always be regenerated. |

Keep `container/lib.sh` and `container/lib.ps1` in sync when changing container options, and update
`CONTRIBUTING.md` and this document.

---

## 10. Troubleshooting

### 10.1 Quick diagnostics

Host:

```bash
podman version
podman info --format '{{.Host.Security.Rootless}} {{.Store.GraphDriverName}} {{.Host.OS}}/{{.Host.Arch}}'
podman ps -a --filter name=asi-dev
podman logs --tail 50 asi-dev
podman image ls localhost/asi-dev
podman volume ls --filter name=asi-dev
podman secret ls                                   # names only, never the value
podman port asi-dev
podman inspect asi-dev --format '{{json .Mounts}}'
curl -s -o /dev/null -w '%{http_code}\n' https://llm.ki.k8s.rz.uni-potsdam.de/v1/models
test -d .git && echo "normal clone" || echo "worktree or not a repository root"   # must be a normal clone
```

Container (`./start.sh`, or `podman exec -it asi-dev bash --login`):

```bash
id                                      # expect uid=1000(lean) gid=1000(lean)
command -v lean lake leanblueprint opencode xelatex dot bundle
lean --version && elan show
ls -ld /workspace /workspace/.lake      # both owned by lean
df -h /workspace /workspace/.lake /home/lean
test -s /run/secrets/uni-potsdam-api-key && echo "API key file present"
tail -n 50 ~/.local/state/devenv/opencode-server.log
curl -s -o /dev/null -w '%{http_code}\n' -u "opencode:$OPENCODE_PASSWORD" http://127.0.0.1:4096/api/info  # expect 200
printf 'Authorization: Bearer %s\n' "$(cat /run/secrets/uni-potsdam-api-key)" \
  | curl -s -o /dev/null -w '%{http_code}\n' -H @- https://llm.ki.k8s.rz.uni-potsdam.de/v1/models       # expect 200
```

To capture a complete setup log: `./setup.sh 2>&1 | tee setup.log`.

### 10.2 Known failure modes

| Symptom | Cause | Solution |
| --- | --- | --- |
| Image build fails in `bundle install` with `Gem::Ext::BuildError: ERROR: Failed to build gem native extension` / `An error occurred while installing openssl (4.0.2)` | Missing C headers for a native gem. **This happened in the first real build:** `openssl` 4.0.2 needed `libssl-dev`. | Fixed in commit `a1297aa` (added `libssl-dev`, and `libffi-dev` for `ffi` on arm64). For a new case: read the compiler error (e.g. `fatal error: openssl/ssl.h: No such file or directory`), find the package providing the header, add it to the APT list, rerun `./setup.sh`. See 10.3. |
| `cannot find UID/GID for user …: no subuid ranges found` | Linux user has no subordinate IDs | `sudo usermod --add-subuids 100000-165535 --add-subgids 100000-165535 "$USER"`, then `podman system migrate`. |
| `Podman must run rootless` | Rootful Podman or Podman machine | Linux: do not use `sudo`. macOS/Windows: `podman machine stop; podman machine set --rootful=false; podman machine start`. |
| `Podman is installed but not working` | Podman machine not running (macOS/Windows) | `podman machine start` or start it in Podman Desktop. |
| Error about `keep-id:uid=1000,gid=1000` or `--pull=newer` | Podman too old | Upgrade to Podman ≥ 4.4. |
| `address already in use` when starting | Port 4096/8000/4000 used by another program | `DEVENV_OPENCODE_PORT=4097 ./setup.sh` (etc.); use the same variables for later `start.sh` calls so the printed URLs are correct. |
| `no such secret` on `podman start` | Secret deleted after container creation | `./setup.sh --api-key`. |
| OpenCode shows `UnexpectedStatus: 500` or errors on every request | API key file missing/empty, API unreachable, or model not available | Check `test -s /run/secrets/…`, the two `curl` checks in 10.1, `podman logs asi-dev`, the server log. Missing key file was verified to produce HTTP 500. |
| `setup.sh`: “The university API rejected this key” (401/403) | Wrong or expired key | Obtain a valid key; `./setup.sh --api-key`. |
| `setup.sh`: “Could not reach the university API (HTTP status '000')” | No network path to the API | Connect to the university network or VPN; check proxies. The key is stored anyway. |
| Browser asks for a password at `localhost:4096` | Basic authentication | User `opencode`; password from `./start.sh` or `podman exec asi-dev cat /home/lean/.config/devenv/opencode-web-password`. |
| `opencode` in the terminal shows no sessions from the browser | Shell is not a login shell, so the wrapper function is missing | Use `./start.sh`, or run `opencode --server http://127.0.0.1:4096` with `OPENCODE_PASSWORD` set. |
| `lake build` compiles Mathlib for hours | Cache not downloaded or not matching the manifest | Ctrl+C, `lake exe cache get`, `lake build`. |
| `Permission denied` writing `/workspace/.lake` | Volume `asi-dev-lake` created with wrong ownership | Recreate that volume. Only regenerable build data is lost (Mathlib is downloaded again): `podman rm -f asi-dev && podman volume rm asi-dev-lake && ./setup.sh`. |
| `Permission denied` writing `/home/lean` | Volume `asi-dev-home` created with wrong ownership | First check with `podman exec asi-dev ls -ln /home/lean`. Recreating `asi-dev-home` is **destructive**: it deletes the OpenCode sessions and settings, the web password, the container's Git config and shell history, and everything else under `/home/lean` (Section 13). Export it first (`podman volume export asi-dev-home --output asi-dev-home.tar`), then `podman rm -f asi-dev && podman volume rm asi-dev-home && ./setup.sh`. |
| `Permission denied` in `/workspace` on Fedora/RHEL | SELinux label | The scripts add `:Z`; rerun `./setup.sh`. Never put the repository in `$HOME` itself or a system directory. |
| `fatal: not a git repository: /…/.git/worktrees/…` inside the container | The checkout is a Git worktree | Use a normal clone (Section 12). |
| `fatal: detected dubious ownership` | Unexpected UID mapping | `/workspace` is marked safe system-wide; check `id` and `ls -ln /workspace`. |
| `Please tell me who you are` on commit | No Git identity passed | Section 8.3. |
| `/usr/bin/env: 'bash\r': No such file or directory` | Scripts checked out with CRLF line endings (Windows) | Ensure `.gitattributes` is present; `git rm --cached -r . && git reset --hard` (only with no uncommitted changes) or re-clone. |
| LaTeX: `File 'xyz.sty' not found` | Package not in the TeX Live subset | Add the Ubuntu package (Section 9), rebuild. |
| `leanblueprint web` reports `ghostscript`/`gs` or `dvisvgm` missing, or pictures are missing from the web Blueprint | The packages `ghostscript` and `dvisvgm` are not in the image (observed; Section 4.4) | Known issue. The placeholder Blueprint builds despite the message. To fix it, add `ghostscript dvisvgm` to the APT list in `container/Containerfile` and rebuild (maintainers; Section 12.3). |
| `leanblueprint checkdecls` reports missing declarations | `\lean{…}` name wrong, or project not built | `lake build`, then check the names. |
| `serve-homepage` fails offline or with GitHub API errors | Remote theme and GitHub metadata need internet | Connect to the internet; warnings about GitHub authentication can be ignored. |
| Build or `lake build` killed, out of memory (macOS/Windows) | Podman machine has too little RAM | `podman machine stop; podman machine set --memory 8192; podman machine start`. |
| `no space left on device` | Disk or Podman machine disk full | `podman system df`, `podman image prune`; increase the machine disk (`podman machine set --disk-size …`). |

### 10.3 Procedure for image build failures

1. Run `./setup.sh 2>&1 | tee setup.log` and locate the first `Error:` / failing `STEP`.
2. Reproduce the failing step interactively in the base image:
   ```bash
   podman run --rm -it docker.io/library/ubuntu:26.04 bash
   # inside: apt-get update && apt-get install -y <packages from the Containerfile> …
   ```
3. For gem failures, the extension's `mkmf.log` path is printed in the error; the relevant line is
   usually `fatal error: <header>.h: No such file or directory`. Map the header to a package
   (`openssl/*.h` → `libssl-dev`, `ffi.h` → `libffi-dev`, `zlib.h` → `zlib1g-dev`,
   `yaml.h` → `libyaml-dev`, `libxml/*.h` → `libxml2-dev`).
4. Add the package to the APT list in `container/Containerfile` (with a comment), rerun `./setup.sh`.
5. Do not change pinned gem versions to work around missing system packages.

---

## 11. Validation status

Recorded on 1 December 2026. Two kinds of test were carried out:

- **Container**: the real image built from this Containerfile (commit `a1297aa`, i.e. with
  `libssl-dev` and `libffi-dev`), run on a Linux x86-64 host with rootless Podman using the scripts
  in this repository.
- **Session**: the maintainers' earlier development session, an Ubuntu 26.04 container with Lean,
  LaTeX and OpenCode installed directly. This was **not** the image built from this Containerfile.

### 11.1 Passed

| Test | Where | Result |
| --- | --- | --- |
| Image build (`podman build` via `setup.sh`) | container, Linux x86-64 | Successful |
| `setup.sh`, `start.sh`, `stop.sh` | container, Linux x86-64 | Successful |
| `lake exe cache get` | container, Linux x86-64 | All 9,117 Mathlib cache files downloaded and decompressed |
| `lake build` | container, Linux x86-64 | Successful (18,254 jobs) |
| Lean and OpenCode versions | container, Linux x86-64 | Lean 4.36.0 and OpenCode 2.0.16 confirmed inside the container |
| `leanblueprint pdf`, `web`, `checkdecls` | container, Linux x86-64 | Successful with the placeholder Blueprint. `ghostscript` and `dvisvgm` were reported missing (Section 4.4) |
| Interactive OpenCode with the university API | container, Linux x86-64 | Successful, including a small Lean formalisation task |
| Complete removal (container, image, volumes, secret; Section 13) | container, Linux x86-64 | Successful |
| `lake exe cache get` + `lake build` with Lean v4.36.0 / Mathlib v4.36.0 | session | Build completed successfully (18,254 jobs); `.lake` ≈ 7.4 GB, Mathlib cache ≈ 0.9 GB |
| University API reachability and model list | session | `GET /v1/models` → 401 without key, list returned with key; all four configured model IDs present |
| OpenCode 2.0.16 with `uni-potsdam/claude-sonnet-5-5` via `opencode serve` + `opencode run --server` | session | Agent created a file and executed a shell command |
| OpenCode web UI and authentication | session | Page served; `/api/info` → 401 without or with wrong password, 200 with password |
| Configuration via `OPENCODE_CONFIG` | session | Provider and default model taken from that file |
| `OPENCODE_DISABLE_PROJECT_CONFIG=1` | session | Project `opencode.json` ignored; project `AGENTS.md` still applied |
| Missing API key file | session | Server answers HTTP 500 (documented failure mode) |
| Static checks | session | `bash -n` on all shell scripts; `container/opencode.json` parses as JSON |
| OpenCode npm platform packages 2.0.16 | session | `cli-linux-x64` contains `package/bin/opencode`; `cli-linux-arm64` exists |
| `libssl-dev`, `libffi-dev` available in Ubuntu 26.04 | session | Package candidates exist |

### 11.2 Failed and fixed

| Test | Where | Result |
| --- | --- | --- |
| First image build | container, Linux x86-64 | Failed in `bundle install` building `openssl` 4.0.2 (missing `libssl-dev`). Fixed in `a1297aa` together with a review of all native gem dependencies. The rebuild after the fix succeeded (Section 11.1). |

### 11.3 Not yet verified

Unless a test is listed in Section 11.1, treat it as unverified, in particular:

- **Persistence across container recreation:** files, `.lake`, caches and OpenCode history survive
  `setup.sh`, and a repeated `setup.sh` does not download Mathlib again. Persistence across
  `stop.sh`/`start.sh` is also not explicitly recorded.
- **Jekyll serving:** `serve-homepage` at `localhost:4000`.
- **Blueprint web server:** `serve-blueprint` at `localhost:8000`.
- **Blueprint with pictures:** a Blueprint that needs `ghostscript`/`dvisvgm` (Section 4.4).
- **OpenCode details:** browser access through the published port and its password protection
  inside the container; whether the permission prompts behave as configured; the three models other
  than Claude Sonnet 5.5.
- **`setup.sh --api-key`:** replacing the key.
- **Windows:** the PowerShell scripts and the Windows platform.
- **macOS:** the platform and the arm64 image build (Apple silicon).
- **VS Code:** attaching to the container and the InfoView (Section 5).
- **Other Linux setups:** distributions with SELinux (`:Z` relabelling), and hosts other than the
  one tested.

### 11.4 Platforms

| Platform | Status |
| --- | --- |
| Linux, x86-64 (rootless Podman) | **Tested on one host:** build, setup/start/stop, Lean, Blueprint, OpenCode, removal (Section 11.1). Items in Section 11.3 unverified |
| macOS (Apple silicon / Intel) | **Not tested (unverified)** |
| Windows 10/11 (Podman Desktop, WSL 2) | **Not tested (unverified)** |

Remaining acceptance checks on a Linux host (normal clone, not a worktree):

```bash
./setup.sh                          # after a previous setup: must not download Mathlib again
podman exec asi-dev ls /home/lean/.local/share/opencode   # OpenCode data still present
./start.sh
#   inside: serve-blueprint     (open http://localhost:8000; Ctrl+C)
#   inside: serve-homepage      (open http://localhost:4000; Ctrl+C)
exit
curl -s -o /dev/null -w '%{http_code}\n' http://127.0.0.1:4096/api/info   # expect 401
./setup.sh --api-key                # replace the key, then check OpenCode still answers
```

---

## 12. Known issues and outstanding tasks

### 12.1 Verified behaviour versus planned behaviour

Verified in the real container on one Linux x86-64 host (Section 11.1): image build, setup, start and
stop scripts, Mathlib cache download, `lake build`, Lean and OpenCode versions, Blueprint PDF, web
and declaration checks (placeholder Blueprint), interactive OpenCode with the university API
including a small Lean task, and complete removal.

Implemented but **not yet verified**: everything in Section 11.3. This includes persistence across
container recreation, Jekyll serving, Windows, macOS and VS Code.

### 12.2 Known limitations

- **Not yet on `main`**, and the feature branch has not been pushed (availability note at the top).
- **`ghostscript` and `dvisvgm` are missing** from the image. Their absence was reported during the
  Blueprint build. The placeholder Blueprint still builds, but pictures in a future Blueprint
  probably will not (Section 4.4).
- **Git worktrees are not supported** (the `.git` file references a host path). Use a normal clone.
- **No Git credentials in the container**: push on the host; pull on the host if the remote uses SSH.
- **Safeguards are not guarantees.** The agent can modify everything in `/workspace`, including
  `.git/`, and can read the API key file (Section 6.3).
- **`CONTRIBUTING.md` understates the effect of removing volumes.** Its troubleshooting row calls
  removing both volumes deleting “only the cached build data”. Removing `asi-dev-home` also deletes
  OpenCode sessions, settings and other user data (Section 13). It also lists Linux as “host-side
  testing pending”. Both should be corrected when `CONTRIBUTING.md` is next edited.
- **API key application process and VPN requirement are undocumented** – to be added by the
  maintainers (official link, whether VPN is needed off-campus).
- **Reproducibility gaps**: base image by tag (not digest); elan installer from `master`; pygraphviz
  and Lean Blueprint's dependencies unpinned; APT packages follow Ubuntu 26.04 updates.
- **Differences from CI**: TeX Live subset instead of `texlive-full`; Ruby 3.3 instead of 3.4;
  Lean Blueprint pinned at 0.0.20 while CI installs the latest.
- **Only Claude Sonnet 5.5 was tested** for agentic use; the other three models are only listed.
- **Permission rules are not a sandbox** (Section 6.3). `git branch *` also asks for harmless
  listing commands such as `git branch`.
- **OpenCode web UI**: the static page loads without authentication (the API does not). Browser
  access through the published port has not been verified in the container.
- **No Lean language server configured for OpenCode**; the agent verifies with `lake build` /
  `lake env lean`.
- **Extra elan toolchains** downloaded at run time are lost on container recreation.
- **Container and volume names are global** per Podman user (`asi-dev`); use `DEVENV_NAME` for a
  second clone.
- Locally served home page lacks the Blueprint/API documentation that CI copies into it.

### 12.3 Outstanding tasks

1. Add `ghostscript` and `dvisvgm` to the APT list in `container/Containerfile`, rebuild, and confirm
   that the messages disappear (implementation change; not done here).
2. Run the remaining acceptance checks (Section 11.4). They cover persistence across `setup.sh`,
   `serve-blueprint`, `serve-homepage`, browser access and `setup.sh --api-key`.
3. Update the platform table and troubleshooting row in `CONTRIBUTING.md` (Section 12.2).
4. Push `feature/development-environment`, open a pull request and merge it into `main`. Then update
   the availability note at the top of this document.
5. Test macOS (Apple silicon) and Windows; update the platform tables.
6. Document how to obtain the university API key and whether the VPN is required.
7. Test the three remaining models with tool use, or remove them.
8. Test the VS Code attachment procedure (Section 5).
9. Consider pinning the base image digest and the elan version.

---

## 13. Removing the environment

```bash
./stop.sh
podman rm -f asi-dev                               # container (files are safe on the host)
podman volume rm asi-dev-lake asi-dev-home         # build data AND all user data in /home/lean
podman secret rm uni-potsdam-api-key               # stored API key
podman rmi localhost/asi-dev:latest                # image
```

This complete removal was tested successfully on Linux x86-64 (Section 11.1).

What each volume removal destroys:

- **`asi-dev-lake`**: only regenerable data (Mathlib, dependencies, build outputs). The next
  `./setup.sh` downloads Mathlib again.
- **`asi-dev-home`**: **persistent user data that cannot be regenerated**. This includes all
  OpenCode sessions and conversation history, OpenCode settings and other OpenCode data, the web
  password (a new one is generated), the container's `~/.gitconfig` and shell history, the
  VS Code server and extensions installed in the container, and any other files saved under
  `/home/lean`. It also deletes the Mathlib download cache. Export the volume first if any of this
  is needed: `podman volume export asi-dev-home --output asi-dev-home.tar`.

The repository folder on the host is not affected by any of these commands.

---

## 14. Glossary

- **Podman / rootless**: container engine; *rootless* means it runs entirely as the normal user.
- **Image / container**: the image is the read-only template (`localhost/asi-dev:latest`); the
  container (`asi-dev`) is the running instance created from it.
- **Volume**: Podman-managed persistent storage that outlives containers.
- **Bind mount**: a host folder made visible inside the container.
- **Podman secret**: a value stored by Podman and mounted into containers as a file.
- **Podman machine**: the Linux virtual machine Podman uses on macOS and Windows.
- **elan / Lake**: Lean's toolchain manager and build tool.
- **Mathlib cache**: prebuilt Mathlib files downloaded by `lake exe cache get`.
- **Blueprint**: LaTeX document linking informal mathematics to Lean declarations
  (`leanblueprint`).
- **OpenCode**: open-source AI coding agent with terminal and browser interfaces.

---

## 15. Guidance for AI assistants

You are helping a colleague with this development environment. You have no access to previous
conversations; this document is your context. Assume the colleague is a mathematician who may be
unfamiliar with containers and terminals: give exact commands, one step at a time, and explain what
each does.

### 15.1 Ground rules

- **Never ask for, print or log the API key or the web password.** Do not suggest
  `podman secret inspect --showsecret`, `cat /run/secrets/…` on its own, or `env` dumps that could
  contain secrets. Use the presence checks and `curl` status-code checks from Section 10.1.
- **Never suggest `sudo podman`** or rootful Podman, `--privileged`, or disabling SELinux.
- **Never suggest deleting the repository folder.** Before suggesting `podman volume rm`, say what
  will be lost (Section 13). In particular, removing `asi-dev-home` irrecoverably deletes OpenCode
  sessions, settings and other user data. Suggest an export first, and never present it as “only
  clearing caches”. Prefer `./setup.sh` for recreating the container.
- **Never suggest committing, pushing or force-pushing** on the colleague's behalf without them
  understanding it; pushing happens on the host.
- **Do not describe the safeguards as guarantees.** Permission prompts, `AGENTS.md` and the absence
  of Git credentials reduce risk but can be bypassed (Section 6.3). Recommend reviewing
  `git status`, `git diff` and `git log` before every push.
- The environment is not yet on `main` (availability note at the top). If the colleague cannot find
  `setup.sh`, check which branch they have checked out.
- Changes in `container/` or `lean-toolchain`/`home_page/Gemfile*` take effect only after
  `./setup.sh` (image rebuild). Changes to Lean or Blueprint files do not need a rebuild.
- Do not change pinned versions (Lean, Mathlib, OpenCode, Lean Blueprint, gems) to work around an
  environment problem; fix the environment instead, or escalate to the maintainers.
- Distinguish verified facts from assumptions; Section 11 lists what has actually been tested.

### 15.2 Information to request first

1. Operating system and CPU (Linux distribution, macOS on Apple silicon/Intel, Windows version).
2. Output of `podman version` and
   `podman info --format '{{.Host.Security.Rootless}} {{.Host.OS}}/{{.Host.Arch}}'`.
3. The exact command run and the complete error output (for setup: `setup.log` from
   `./setup.sh 2>&1 | tee setup.log`, focusing on the first error).
4. `git log --oneline -1` in the repository, and whether `.git` is a directory (normal clone) or a
   file (worktree).
5. Results of the relevant diagnostics from Section 10.1.

### 15.3 Triage order

1. **Podman layer** – installed, running (machine on macOS/Windows), rootless, sub-UIDs, version.
2. **Image build** – first failing `STEP`; missing APT package (Section 10.3); network to
   `archive.ubuntu.com`, `pypi.org`, `rubygems.org`, `registry.npmjs.org`, `github.com`,
   `raw.githubusercontent.com`.
3. **Container creation/start** – `podman ps -a`, `podman logs asi-dev`; port conflicts; missing
   secret; mount and SELinux problems.
4. **Lean layer** – `lean --version`, `elan show`, ownership of `/workspace/.lake`,
   `lake exe cache get`, then `lake build`.
5. **Blueprint/Jekyll layer** – `leanblueprint` error output, missing TeX packages, `checkdecls`
   names, internet access for Jekyll.
6. **OpenCode layer** – server log, key presence, API reachability (`000` → network/VPN, `401` →
   key, `200` → fine), password, login shell vs. non-login shell.

### 15.4 Key facts at a glance

| Item | Value |
| --- | --- |
| Container / image / volumes | `asi-dev` / `localhost/asi-dev:latest` / `asi-dev-lake`, `asi-dev-home` |
| Secret / mount | `uni-potsdam-api-key` / `/run/secrets/uni-potsdam-api-key` |
| Container user | `lean`, UID/GID 1000 (host user mapped via `keep-id`) |
| Project path | `/workspace` (bind mount); build outputs in `/workspace/.lake` (volume) |
| Tools | `/opt/elan/bin` (Lean), `/opt/venv/bin` (Blueprint), `/opt/devenv/bin` (helpers), `/usr/local/bin/opencode` |
| OpenCode config | `/opt/devenv/opencode.json` (`OPENCODE_CONFIG`), project config disabled |
| OpenCode server | `opencode serve --hostname 0.0.0.0 --port 4096`, started by `/opt/devenv/bin/entrypoint.sh` |
| Logs | `podman logs asi-dev`; `/home/lean/.local/state/devenv/opencode-server.log` |
| Ports (host, 127.0.0.1) | 4096 OpenCode, 8000 Blueprint, 4000 Jekyll |
| API | `https://llm.ki.k8s.rz.uni-potsdam.de/v1`, default model `microsoft/claude-sonnet-5-5` |
| Versions | Ubuntu 26.04, Lean v4.36.0, Mathlib v4.36.0, OpenCode 2.0.16, Lean Blueprint 0.0.20, Jekyll 3.10.0 |

### 15.5 When to escalate

Escalate to the project maintainers (via a GitHub issue, without secrets) when a fix would require
changing the Containerfile, the OpenCode configuration or pinned versions, when the university API
itself is failing for valid keys, or when a platform marked “not tested” shows a problem that the
procedures above do not resolve. Platforms and features marked “not tested” or “not verified” in
Section 11 are unverified, so problems there may be genuine defects of the environment. Include the
information from Section 15.2.
