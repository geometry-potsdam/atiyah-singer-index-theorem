#!/usr/bin/env bash
# One-time setup of the development environment; run it again to update.
#
#   ./setup.sh            build the image, create the container, fetch Mathlib, build the project
#   ./setup.sh --api-key  additionally replace the stored University of Potsdam API key
set -euo pipefail
source "$(dirname "${BASH_SOURCE[0]}")/container/lib.sh"

replace_key=false
case "${1:-}" in
  "") ;;
  --api-key) replace_key=true ;;
  -h | --help) sed -n '2,6p' "$0"; exit 0 ;;
  *) die "Unknown option '$1'. Use --help for usage." ;;
esac

prompt_api_key() {
  local key status
  echo "Please enter your University of Potsdam API key."
  echo "(The input is hidden. It is stored as a Podman secret, never in the repository.)"
  IFS= read -rs -p "API key: " key
  echo
  [ -n "$key" ] || die "No API key entered."

  if command -v curl >/dev/null 2>&1; then
    status="$(printf 'Authorization: Bearer %s\n' "$key" \
      | curl -s -o /dev/null -w '%{http_code}' -m 15 -H @- "$API_URL/models" || true)"
    case "$status" in
      200) info "The API key works." ;;
      401 | 403) die "The university API rejected this key. Please check it and run ./setup.sh --api-key again." ;;
      *) warn "Could not reach the university API (HTTP status '$status'). Are you on the university network or VPN? The key is stored anyway." ;;
    esac
  fi

  if secret_exists; then
    podman secret rm "$API_KEY_SECRET" >/dev/null
  fi
  printf '%s' "$key" | podman secret create "$API_KEY_SECRET" - >/dev/null
  info "API key stored as Podman secret '$API_KEY_SECRET'."
}

require_podman
cd "$REPO_DIR"

# The container must be removed before its secret can be replaced; it is
# recreated below. Volumes (Lean caches, OpenCode data) are kept.
if container_exists; then
  info "Removing the old container (your files and caches are kept)."
  podman rm --force --time 20 "$DEVENV_NAME" >/dev/null
fi

if $replace_key || ! secret_exists; then
  prompt_api_key
fi

info "Building the container image (the first time this takes a while)."
podman build --pull=newer --tag "$IMAGE" --file container/Containerfile .

info "Creating the container."
create_container
podman start "$DEVENV_NAME" >/dev/null
wait_for_container

info "Downloading the prebuilt Mathlib cache and building the project."
podman exec --workdir /workspace "$DEVENV_NAME" bash -lc 'lake exe cache get && lake build'

info "Setup complete. Start working with: ./start.sh"
print_access_info
