#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
lean --version
lean -DwarningAsError=true -o "$tmp/AcquisitionFixedPoint.olean" research/AcquisitionFixedPoint.lean > "$tmp/parent.log"
lean -DwarningAsError=true -o "$tmp/DelayOwnership.olean" research/delay-ownership/DelayOwnership.lean >> "$tmp/parent.log"
lean -DwarningAsError=true -o "$tmp/WeightedReuse.olean" research/weighted-reuse/WeightedReuse.lean >> "$tmp/parent.log"
lean -DwarningAsError=true -o "$tmp/JointCompression.olean" research/joint-compression/JointCompression.lean | tee "$tmp/audit.log"
python3 - "$tmp/audit.log" <<'PY'
import re,sys
s=open(sys.argv[1]).read()
rows=re.findall(r"depends on axioms: \[([^\]]*)\]",s)
if len(rows)+s.count("does not depend on any axioms")!=13:
    raise AssertionError(s)
for row in rows:
    if not {x.strip() for x in row.split(",")} <= {"propext","Classical.choice","Quot.sound"}:
        raise AssertionError(row)
print("13 named standard-axiom audits")
PY
leanchecker -v JointCompression
