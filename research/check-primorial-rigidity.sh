#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

if [[ "$(cat lean-toolchain)" != "leanprover/lean4:v4.36.0" ]]; then
  echo "Unexpected Lean pin"; exit 1
fi
echo "PIN=$(cat lean-toolchain)"
lean --version

build_dir="$(mktemp -d)"
trap 'rm -rf "$build_dir"' EXIT

lean -DwarningAsError=true -o "$build_dir/AcquisitionFixedPoint.olean" \
  research/AcquisitionFixedPoint.lean >"$build_dir/donor.log"
LEAN_PATH="$build_dir" lean -DwarningAsError=true \
  research/PrimorialRigidity.lean | tee "$build_dir/audit.log"

python3 - "$build_dir/audit.log" <<'PY'
from pathlib import Path
import re, sys
src = Path("research/PrimorialRigidity.lean").read_text()
assert not re.search(r"(?m)^\s*(?:sorry|admit|axiom|unsafe)\b", src), "source admission"
raw = Path(sys.argv[1]).read_text()
results = re.findall(r"'Erdos460\.PrimorialRigidity\.(\w+)' depends on axioms: \[([^\]]*)\]", raw)
expected = {
 "one_selected", "anchor_blocks", "small_blocked", "first_missing_prime_selected",
 "prefix_forces_primes", "primes_force_quiet", "quiet_prefix_iff",
 "primorial_dvd_iff", "quiet_prefix_primorial_iff", "exact_positive_prefix_iff",
 "first_escape", "quiet_prefix_height"
}
found = [name for name, _ in results]
assert len(found) == len(expected) and set(found) == expected, (found, expected)
standard = {"propext", "Classical.choice", "Quot.sound"}
for name, ax in results:
    actual = {a.strip() for a in ax.split(",") if a.strip()}
    assert actual <= standard, (name, actual)
print(f"PRIMORIAL_RIGIDITY_EXIT=0; audited {len(results)} named declarations")
PY
