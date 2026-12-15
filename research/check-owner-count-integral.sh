#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
toolchain=leanprover/lean4:v4.36.0
lean +"$toolchain" --version
lean +"$toolchain" -DwarningAsError=true -o "$tmp/AcquisitionFixedPoint.olean" research/AcquisitionFixedPoint.lean | tee "$tmp/parent.log"
LEAN_PATH="$tmp" lean +"$toolchain" -DwarningAsError=true research/OwnerCountIntegral.lean | tee "$tmp/integral.log"
python3 - "$tmp/integral.log" <<'PY'
import re, sys
from pathlib import Path
s = Path(sys.argv[1]).read_text()
audits = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", s)
if len(audits) != 15:
    raise SystemExit(f"expected 15 declaration audits, found {len(audits)}")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, ax in audits:
    if set(x.strip() for x in ax.split(",")) - allowed:
        raise SystemExit(f"unexpected axiom in {name}: {ax}")
print("15 declaration audits passed")
PY
python3 -O research/acquisition-fixed-point.py
