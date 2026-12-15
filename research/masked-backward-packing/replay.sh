#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
root="$PWD"
test "$(cat lean-toolchain)" = "leanprover/lean4:v4.36.0"
lean --version | grep -F '4.36.0'
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build"
cd research
lean -DwarningAsError=true -o "$build/AcquisitionFixedPoint.olean" AcquisitionFixedPoint.lean > "$build/parent.log"
lean -DwarningAsError=true -o "$build/MaskedBackwardPacking.olean" MaskedBackwardPacking.lean | tee "$build/audit.log"
python3 - "$build/audit.log" <<'PY'
import re, sys
s = open(sys.argv[1]).read()
rows = re.findall(r"depends on axioms: \[([^\]]*)\]",s)
assert len(rows)+s.count("does not depend on any axioms")==6,s
for row in rows:
    assert {x.strip() for x in row.split(",")} <= {"propext","Classical.choice","Quot.sound"},row
PY
# Explicit source audit of the new module; parent is a pinned merged dependency.
if grep -nE '\b(sorry|admit|axiom|native_decide)\b' MaskedBackwardPacking.lean; then
  echo "unexpected proof escape in new source" >&2
  exit 1
fi
cd "$root"
python3 research/masked-backward-packing/check.py
python3 -O research/masked-backward-packing/check.py
