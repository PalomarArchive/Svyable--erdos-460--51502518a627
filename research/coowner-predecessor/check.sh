#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
(cd ..; lean -DwarningAsError=true -o "$tmp/AcquisitionFixedPoint.olean" AcquisitionFixedPoint.lean) > "$tmp/parent.log"
LEAN_PATH="$tmp" lean -DwarningAsError=true CoownerPredecessor.lean | tee "$tmp/audit.log"
python3 - "$tmp/audit.log" <<'PY'
import re,sys
from pathlib import Path
lines=Path(sys.argv[1]).read_text().splitlines()
expected={"coowner_predecessor_separation","eligible_delayed_large_blocker","close_rows_no_shared_large_prime","distinct_prime_product_dvd","close_delayed_rows_owner_separation"}
seen=set()
for line in lines:
    m=re.fullmatch(r"'Erdos460\.Acquisition\.([^']+)' depends on axioms: \[([^\]]*)\]",line)
    if not m or not set(m[2].split(", ")) <= {"propext","Quot.sound","Classical.choice"}:
        raise SystemExit("Unexpected audit line: "+line)
    seen.add(m[1])
if len(lines)!=len(expected) or seen!=expected:
    raise SystemExit("Incomplete audit")
print("PASS: five declarations, standard axioms only")
PY
python3 -O replay.py
