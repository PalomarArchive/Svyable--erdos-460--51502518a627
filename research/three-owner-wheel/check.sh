#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
(
  cd research
  lean -DwarningAsError=true -o "$tmp/AcquisitionFixedPoint.olean" AcquisitionFixedPoint.lean > "$tmp/parent.log"
  export LEAN_PATH="$tmp"
  cd three-owner-wheel
  lean -DwarningAsError=true ThreeOwner.lean
) | tee "$tmp/audit.log"
python3 - "$tmp/audit.log" <<'PY'
import re,sys
from pathlib import Path
s=Path(sys.argv[1]).read_text()
rows=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",s,re.S)
names={"genuine_fixture","exclusion_controls","b_selected","no_before_b","after_b_iff_rough","selected_shift_smooth","quarter_row"}
if len(rows)!=len(names) or {name.rsplit(".",1)[-1] for name,_ in rows}!=names:
    raise SystemExit(s)
for _,ax in rows:
    if not {x.strip() for x in ax.split(",")} <= {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit(ax)
if re.sub(r"'[^']+' depends on axioms: \[[^\]]*\]","",s,flags=re.S).strip():
    raise SystemExit(s)
print("PASS: 7 named standard-axiom audits")
PY
python3 research/three-owner-wheel/check.py
python3 -O research/three-owner-wheel/check.py
