# Shared settings and helpers for setup.sh, start.sh and stop.sh.
# shellcheck shell=bash

REPO_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"

# Names can be overridden, e.g. to run environments for two clones side by side.
DEVENV_NAME="${DEVENV_NAME:-asi-dev}"
IMAGE="localhost/${DEVENV_NAME}:latest"
LAKE_VOLUME="${DEVENV_NAME}-lake"
HOME_VOLUME="${DEVENV_NAME}-home"
API_KEY_SECRET="${DEVENV_API_KEY_SECRET:-uni-potsdam-api-key}"
API_URL="https://llm.ki.k8s.rz.uni-potsdam.de/v1"

# Host ports; they are always bound to localhost only.
OPENCODE_PORT="${DEVENV_OPENCODE_PORT:-4096}"
BLUEPRINT_PORT="${DEVENV_BLUEPRINT_PORT:-8000}"
HOMEPAGE_PORT="${DEVENV_HOMEPAGE_PORT:-4000}"

info() { printf '\033[1;34m==>\033[0m %s\n' "$*"; }
warn() { printf '\033[1;33mWarning:\033[0m %s\n' "$*" >&2; }
die() { printf '\033[1;31mError:\033[0m %s\n' "$*" >&2; exit 1; }

require_podman() {
  command -v podman >/dev/null 2>&1 \
    || die "Podman is not installed. See CONTRIBUTING.md, section 'Prerequisites'."
  podman info >/dev/null 2>&1 \
    || die "Podman is installed but not working. On macOS, run 'podman machine start' first."
  if [ "$(podman info --format '{{.Host.Security.Rootless}}' 2>/dev/null)" != "true" ]; then
    die "Podman must run rootless (as your normal user). Do not use sudo."
  fi
}

container_exists() { podman container exists "$DEVENV_NAME"; }

container_running() {
  [ "$(podman container inspect --format '{{.State.Running}}' "$DEVENV_NAME" 2>/dev/null)" = "true" ]
}

secret_exists() { podman secret inspect "$API_KEY_SECRET" >/dev/null 2>&1; }

create_container() {
  local label="" git_name git_email
  # Relabel the bind mount for SELinux on Linux hosts (no effect elsewhere).
  [ "$(uname -s)" = "Linux" ] && label=":Z"

  local -a git_env=()
  git_name="$(git -C "$REPO_DIR" config user.name 2>/dev/null || true)"
  git_email="$(git -C "$REPO_DIR" config user.email 2>/dev/null || true)"
  [ -n "$git_name" ] && git_env+=(-e "GIT_AUTHOR_NAME=$git_name" -e "GIT_COMMITTER_NAME=$git_name")
  [ -n "$git_email" ] && git_env+=(-e "GIT_AUTHOR_EMAIL=$git_email" -e "GIT_COMMITTER_EMAIL=$git_email")

  podman create \
    --name "$DEVENV_NAME" \
    --hostname "$DEVENV_NAME" \
    --init \
    --userns keep-id:uid=1000,gid=1000 \
    --publish "127.0.0.1:${OPENCODE_PORT}:4096" \
    --publish "127.0.0.1:${BLUEPRINT_PORT}:8000" \
    --publish "127.0.0.1:${HOMEPAGE_PORT}:4000" \
    --volume "${REPO_DIR}:/workspace${label}" \
    --volume "${LAKE_VOLUME}:/workspace/.lake" \
    --volume "${HOME_VOLUME}:/home/lean" \
    --secret "${API_KEY_SECRET},type=mount,target=uni-potsdam-api-key,uid=1000,gid=1000,mode=0400" \
    ${git_env[@]+"${git_env[@]}"} \
    "$IMAGE" >/dev/null
}

wait_for_container() {
  local i
  for i in $(seq 1 30); do
    podman exec "$DEVENV_NAME" test -s /home/lean/.config/devenv/opencode-web-password 2>/dev/null && return 0
    sleep 1
  done
  warn "The container is slow to start; continuing anyway."
}

print_access_info() {
  local password
  password="$(podman exec "$DEVENV_NAME" cat /home/lean/.config/devenv/opencode-web-password 2>/dev/null || true)"
  cat <<EOF

  OpenCode in the browser:  http://localhost:${OPENCODE_PORT}
      user name: opencode
      password:  ${password:-<not available yet; run ./start.sh again>}
  Blueprint (after running serve-blueprint):  http://localhost:${BLUEPRINT_PORT}
  Home page (after running serve-homepage):   http://localhost:${HOMEPAGE_PORT}

EOF
}
