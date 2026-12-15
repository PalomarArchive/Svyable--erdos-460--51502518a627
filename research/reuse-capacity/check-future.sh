#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
lean -DwarningAsError=true -o "$tmp/ReuseCapacity.olean" ReuseCapacity.lean > "$tmp/base.log"
diff -u replay.log "$tmp/base.log"
LEAN_PATH="$tmp" lean -DwarningAsError=true -o "$tmp/CofactorDepletion.olean" CofactorDepletion.lean > "$tmp/depletion.log"
diff -u depletion-replay.log "$tmp/depletion.log"
LEAN_PATH="$tmp" lean -DwarningAsError=true FutureSupport.lean > "$tmp/future.log"
diff -u future-replay.log "$tmp/future.log"
python3 - "$tmp/base.log" "$tmp/depletion.log" "$tmp/future.log" <<'PY'
import sys,re
from pathlib import Path
counts=[]
for f in sys.argv[1:]:
    lines=Path(f).read_text().splitlines()
    for line in lines:
        if line.endswith("does not depend on any axioms"): continue
        m=re.fullmatch(r"'[^']+' depends on axioms: \[([^\]]*)\]",line)
        if not m or not set(m[1].split(", ")) <= {"propext","Classical.choice","Quot.sound"}:
            raise SystemExit(line)
    counts.append(len(lines))
if counts != [11,17,12]: raise SystemExit(str(counts))
print("PASS: 40 audited declarations, standard axioms only")
PY
