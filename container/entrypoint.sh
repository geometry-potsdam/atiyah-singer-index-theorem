#!/usr/bin/env bash
# Main process of the development container: keeps the OpenCode server
# (terminal and browser interface) running until the container is stopped.
set -euo pipefail

state_dir="$HOME/.local/state/devenv"
password_file="$HOME/.config/devenv/opencode-web-password"
mkdir -p "$state_dir" "$(dirname "$password_file")"

# Password for the OpenCode web interface. It is generated once and kept in the
# home volume, so it survives restarts and container recreation.
if [ ! -s "$password_file" ]; then
  (umask 077 && head -c 32 /dev/urandom | base64 | tr -dc 'A-Za-z0-9' | head -c 32 > "$password_file")
fi
OPENCODE_PASSWORD="$(cat "$password_file")"
export OPENCODE_PASSWORD

if [ ! -s /run/secrets/uni-potsdam-api-key ]; then
  echo "Warning: no University of Potsdam API key found; OpenCode will not work." >&2
  echo "Run ./setup.sh --api-key on your computer to set one." >&2
fi

server_pid=""
trap 'if [ -n "$server_pid" ]; then kill "$server_pid" 2>/dev/null || true; fi; exit 0' TERM INT

cd /workspace
while true; do
  echo "$(date -Is) starting OpenCode server" >> "$state_dir/opencode-server.log"
  opencode serve --hostname 0.0.0.0 --port 4096 >> "$state_dir/opencode-server.log" 2>&1 &
  server_pid=$!
  wait "$server_pid" || true
  echo "$(date -Is) OpenCode server exited; restarting in 5 seconds" >> "$state_dir/opencode-server.log"
  sleep 5
done
