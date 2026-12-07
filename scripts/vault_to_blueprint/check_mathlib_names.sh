#!/usr/bin/env bash
# Check that every Mathlib declaration named in scripts/vault_to_blueprint/mathlib.py
# exists in the Mathlib version pinned in lake-manifest.json.
set -euo pipefail
cd "$(dirname "$0")/../.."
lake exe checkdecls scripts/vault_to_blueprint/data/mathlib_names.txt
