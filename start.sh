#!/usr/bin/env bash
# Start (or resume) the development environment and open a shell inside it.
# Run it again in another terminal window to open a second shell.
set -euo pipefail
source "$(dirname "${BASH_SOURCE[0]}")/container/lib.sh"

require_podman
container_exists || die "The development environment has not been set up yet. Run ./setup.sh first."

if ! container_running; then
  info "Starting the development environment."
  podman start "$DEVENV_NAME" >/dev/null
  wait_for_container
fi

print_access_info
exec podman exec --interactive --tty --env TERM="${TERM:-xterm-256color}" \
  --workdir /workspace "$DEVENV_NAME" bash --login
