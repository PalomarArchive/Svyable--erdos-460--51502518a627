#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
lean -DwarningAsError=true -o "$tmp/ReuseCapacity.olean" ReuseCapacity.lean > "$tmp/base.log"
diff -u replay.log "$tmp/base.log"
LEAN_PATH="$tmp" lean -DwarningAsError=true CofactorDepletion.lean > "$tmp/depletion.log"
diff -u depletion-replay.log "$tmp/depletion.log"
if grep -E 'sorryAx|\b(sorry|admit)\b' ReuseCapacity.lean CofactorDepletion.lean "$tmp/base.log" "$tmp/depletion.log"; then exit 1; fi
echo 'PASS: exact Lean replay and axiom ledger'
