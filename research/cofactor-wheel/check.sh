#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp research/AcquisitionFixedPoint.lean research/cofactor-wheel/CofactorWheel.lean "$tmp/"
(
  cd "$tmp"
  export LEAN_PATH=.
  lean -DwarningAsError=true -o AcquisitionFixedPoint.olean AcquisitionFixedPoint.lean
  lean -DwarningAsError=true -DautoImplicit=false CofactorWheel.lean | tee audit.log
  python3 - <<'PY'
import re
from pathlib import Path
s=Path('audit.log').read_text()
for short in ['earlier_cofactor_iff','wheel_first_hit','wheel_stride_block','wheel_amplified_forced','unbounded_amplification','cofactor_residue_sync','cofactor_unique_below_wheel']:
    name='Erdos460.Acquisition.CofactorWheel.'+short
    m=re.search(re.escape("'"+name+"'")+r" depends on axioms:\s*\[([^\]]*)\]",s)
    if m is None:
        if "'"+name+"' does not depend on any axioms" not in s:
            raise SystemExit('missing '+name)
        axioms=set()
    else:
        axioms={a.strip() for a in m.group(1).split(',') if a.strip()}
    if not axioms <= {'propext','Classical.choice','Quot.sound'}:
        raise SystemExit(str((name,axioms)))
    print(name,sorted(axioms))
PY
  ! grep -nE '\b(sorry|admit|native_decide)\b' CofactorWheel.lean
)
python3 research/cofactor-wheel/replay.py
python3 -O research/cofactor-wheel/replay.py
