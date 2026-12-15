#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cd "$here/../.."
test "$(git hash-object research/AcquisitionFixedPoint.lean)" = 8f72fe48981c6466fd41659726ad9fea33f56ea1
test "$(cat lean-toolchain)" = leanprover/lean4:v4.36.0
lean --version | grep -F '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cp lean-toolchain research/AcquisitionFixedPoint.lean "$here/Clock.lean" "$out/"
cd "$out"
export LEAN_PATH="$out"
lean -DwarningAsError=true -o AcquisitionFixedPoint.olean AcquisitionFixedPoint.lean > base.log
lean -DwarningAsError=true -o Clock.olean Clock.lean | tee proof.log
python3 - <<'PY'
from pathlib import Path
import re
src = Path("Clock.lean").read_text()
if re.search(r'\b(?:sorry|admit|axiom|native_decide|unsafe)\b',src):
    raise SystemExit("unexpected proof escape")
names = set(re.findall(r"^theorem (\w+)",src,re.M))
rows = re.findall(r"'Erdos460\.Acquisition\.Clock\.(\w+)' depends on axioms: \[([^\]]*)\]",Path("proof.log").read_text())
if len(names)!=19 or names != {name for name,_ in rows}:
    raise SystemExit("missing named audit")
for name, axioms in rows:
    if set(axioms.split(", ")) - {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit(name)
print("standard axioms only",len(names))
PY
leanchecker AcquisitionFixedPoint
leanchecker Clock
python3 "$here/replay.py" | tee normal.log
python3 -O "$here/replay.py" > optimized.log
cmp normal.log optimized.log
echo 'PASS'
