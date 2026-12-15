#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
lean -DwarningAsError=true ForcedDescent.lean > "$tmp/replay.log"
diff -u replay.log "$tmp/replay.log"
python3 - "$tmp/replay.log" <<'PY'
import re,sys
from pathlib import Path
lines=Path(sys.argv[1]).read_text().splitlines()
if len(lines)!=20: raise SystemExit(f"expected 20 audits, got {len(lines)}")
for line in lines:
    if line.endswith("does not depend on any axioms"): continue
    m=re.fullmatch(r"'[^']+' depends on axioms: \[([^\]]*)\]",line)
    if not m or not set(m[1].split(", ")) <= {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit(line)
print("PASS: 20 core Lean declarations, standard axioms only")
PY
if grep -nE 'sorryAx|\b(sorry|admit)\b' ForcedDescent.lean; then exit 1; fi
