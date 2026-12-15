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
if re.search(r"(?m)^\s*(?:sorry|admit|axiom|unsafe)\b", src):
    raise SystemExit("source admission")
raw = Path(sys.argv[1]).read_text()
results = re.findall(r"'Erdos460\.PrimorialRigidity\.(\w+)' depends on axioms: \[([^\]]*)\]", raw)
expected = {
 "one_selected", "anchor_blocks", "small_blocked", "first_missing_prime_selected",
 "prefix_forces_primes", "primes_force_quiet", "quiet_prefix_iff",
 "primorial_dvd_iff", "quiet_prefix_primorial_iff", "exact_positive_prefix_iff",
 "first_escape", "quiet_prefix_height",

 "gap_dvd_mark", "two_shadows_exclude", "rejection_has_blocker",
 "rejection_iff_shadow", "positive_owner_excludes_anchor", "singleton_shadow_residue",
 "shadow_infers_anchor", "trace_sound", "trace_modulus", "trace_height",
 "trace_seed_two", "trace_two_seven", "sparse_prefix_fourteen_dvd",
 "n14_late_shadow_control", "n14_trace_control", "n16_missing_shadow_falsifier"
}
found = [name for name, _ in results]
if len(found) != len(expected) or set(found) != expected:
    raise SystemExit((found, expected))
standard = {"propext", "Classical.choice", "Quot.sound"}
for name, ax in results:
    actual = {a.strip() for a in ax.split(",") if a.strip()}
    if not actual <= standard:
        raise SystemExit((name, actual))
print(f"PRIMORIAL_RIGIDITY_EXIT=0; audited {len(results)} named declarations")
PY

python3 research/check-shadow-rigidity.py
python3 -O research/check-shadow-rigidity.py
