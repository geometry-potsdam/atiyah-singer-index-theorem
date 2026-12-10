#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

lake exe vbp build
lake build verso/VersoBlog
lake env lean --run Homepage.lean --output _out/www
mkdir -p _out/www/blueprint
cp -R _out/site/html-multi/. _out/www/blueprint/
