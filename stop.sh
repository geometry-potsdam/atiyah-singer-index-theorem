#!/usr/bin/env bash
# Stop the development environment. Nothing is deleted: your files, Lean caches
# and OpenCode history are kept and ./start.sh resumes where you left off.
set -euo pipefail
source "$(dirname "${BASH_SOURCE[0]}")/container/lib.sh"

require_podman
if container_exists && container_running; then
  info "Stopping the development environment."
  podman stop --time 20 "$DEVENV_NAME" >/dev/null
fi
info "Stopped. Your work is saved; run ./start.sh to continue."
