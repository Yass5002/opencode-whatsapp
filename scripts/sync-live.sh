#!/usr/bin/env bash
# Copy the committed bridge source into the live OpenCode plugin path.
# Never edit the live copy directly — edit src/index.ts, commit, then run this.
set -euo pipefail

REPO_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
LIVE_FILE="/root/.config/opencode/plugins/whatsapp/index.ts"

if [ ! -f "$REPO_DIR/src/index.ts" ]; then
  echo "Missing $REPO_DIR/src/index.ts" >&2
  exit 1
fi

mkdir -p "$(dirname "$LIVE_FILE")"
cp "$REPO_DIR/src/index.ts" "$LIVE_FILE"
echo "Synced $REPO_DIR/src/index.ts -> $LIVE_FILE"
