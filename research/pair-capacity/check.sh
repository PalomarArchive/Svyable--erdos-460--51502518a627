#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
(cd ../delay-ownership; lean -DwarningAsError=true -o "$tmp/DelayOwnership.olean" DelayOwnership.lean) > "$tmp/base.log"
LEAN_PATH="$tmp" lean -DwarningAsError=true -o "$tmp/PairCapacity.olean" PairCapacity.lean > "$tmp/pair.log"
python3 - "$tmp/base.log" "$tmp/pair.log" <<'PY'
import re,sys
from pathlib import Path
allowed={'propext','Classical.choice','Quot.sound'}
for file in sys.argv[1:]:
    lines=Path(file).read_text().splitlines()
    if len(lines)!=5: raise SystemExit((file,lines))
    for line in lines:
        if line.endswith('does not depend on any axioms'): continue
        m=re.fullmatch(r"'[^']+' depends on axioms: \[([^\]]*)\]",line)
        if not m or not set(m[1].split(', '))<=allowed: raise SystemExit(line)
    print('\n'.join(lines))
print('PASS: 10 audited declarations (5 new), standard axioms only')
PY
python3 replay.py
python3 -O replay.py
