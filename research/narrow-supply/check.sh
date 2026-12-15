#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp research/AcquisitionFixedPoint.lean "$tmp/"
cp research/narrow-supply/NarrowSupply.lean "$tmp/"
(
  cd "$tmp"
  export LEAN_PATH=.
  lean -DwarningAsError=true -o AcquisitionFixedPoint.olean AcquisitionFixedPoint.lean
  lean -DwarningAsError=true -DautoImplicit=false NarrowSupply.lean | tee audit.log
  python3 - <<'PY'
import re
from pathlib import Path
s=Path('audit.log').read_text()
for short in ['narrow_supply','distinct_prime_of_close','candidate_paid','owner_factor_capacity','narrow_fibre_capacity']:
    name='Erdos460.Acquisition.NarrowSupply.'+short
    m=re.search(re.escape("'"+name+"'")+r" depends on axioms:\s*\[([^\]]*)\]",s)
    if m is None: raise SystemExit('missing '+name)
    axioms={a.strip() for a in m.group(1).split(',') if a.strip()}
    if not axioms <= {'propext','Classical.choice','Quot.sound'}: raise SystemExit(str((name,axioms)))
    print(name,sorted(axioms))
PY
  ! grep -nE '\b(sorry|admit|native_decide)\b' NarrowSupply.lean
)
python3 research/narrow-supply/replay.py
python3 -O research/narrow-supply/replay.py
