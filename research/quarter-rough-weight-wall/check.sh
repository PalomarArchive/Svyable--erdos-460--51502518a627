#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
lake build Finite
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
LOCAL_TMP="$tmp" lake env bash -c 'cd research; lean -DwarningAsError=true -o "$LOCAL_TMP/AcquisitionFixedPoint.olean" AcquisitionFixedPoint.lean > "$LOCAL_TMP/parent.log"; export LEAN_PATH="$LOCAL_TMP:$LEAN_PATH"; cd quarter-rough-weight-wall; lean -DwarningAsError=true QuarterWeightWall.lean' | tee "$tmp/audit.log"
python3 - "$tmp/audit.log" <<'PY'
import re,sys
from pathlib import Path
s=Path(sys.argv[1]).read_text()
rows=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",s,re.S)
names={"row_blocked_by_one","oddPrimeTail_unbounded","quarter_rejected_lower","unbounded_quarter_rejected_bounded_prefix","geometric_bound","shifted_wheel_prefix_bound","oddProduct_odd","oddProduct_dvd","oddWheel_exists","selected_one","odd_wheel_dvd_iff","selected_iff","rejected_prime_row"}
if len(rows)!=len(names) or {name.rsplit(".",1)[-1] for name,_ in rows}!=names:
    raise SystemExit(s)
for _,ax in rows:
    if not {x.strip() for x in ax.split(",")} <= {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit(ax)
if re.sub(r"'[^']+' depends on axioms: \[[^\]]*\]","",s,flags=re.S).strip():
    raise SystemExit(s)
print("PASS: 13 named standard-axiom reports")
PY
python3 research/quarter-rough-weight-wall/check.py
python3 -O research/quarter-rough-weight-wall/check.py
