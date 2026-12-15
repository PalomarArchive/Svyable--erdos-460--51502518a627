#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
proof_dir=research/weighted-hall
lean_bin="${ERDOS460_LEAN_BIN:-$(command -v lean)}"
"$lean_bin" --version
lean_version="$("$lean_bin" --version)"
case "$lean_version" in
  *"version 4.36.0,"*) ;;
  *) printf 'Unexpected Lean: %s\\n' "$lean_version"; exit 1 ;;
esac
python3 - <<'PY'
import json
from pathlib import Path
if Path("lean-toolchain").read_text().strip() != "leanprover/lean4:v4.36.0":
    raise RuntimeError("unexpected Lean pin")
p = next(p for p in json.loads(Path("lake-manifest.json").read_text())["packages"] if p["name"] == "mathlib")
if p["rev"] != "fc4f59e577feb1a4956671bc04ac18aaaf8cd842":
    raise RuntimeError("unexpected Mathlib pin")
PY
build_dir="$(mktemp -d "${TMPDIR:-/tmp}/erdos460-weighted-hall.XXXXXX")"
audit_dir="${ERDOS460_AUDIT_DIR:-$build_dir}"
mkdir -p "$audit_dir"
if [[ -n "${ERDOS460_MATHLIB_PATH:-}" ]]; then
  export LEAN_PATH="$build_dir:$ERDOS460_MATHLIB_PATH"
else
  export LEAN_PATH="$build_dir:$(lake env printenv LEAN_PATH)"
fi
"$lean_bin" -j1 -DwarningAsError=true -o "$build_dir/AcquisitionFixedPoint.olean" research/AcquisitionFixedPoint.lean > "$audit_dir/acquisition.log"
: > "$audit_dir/audit.log"
for module in WeightedHall ScalarBudgetBarrier ActualOwnerHall; do
  "$lean_bin" -j1 -DwarningAsError=true -o "$build_dir/$module.olean" "$proof_dir/$module.lean" | tee -a "$audit_dir/audit.log"
done
python3 "$proof_dir/audit.py" "$audit_dir/audit.log"
python3 "$proof_dir/replay.py" | tee "$audit_dir/replay.log"
python3 -O "$proof_dir/replay.py" | tee "$audit_dir/replay-optimized.log"
python3 "$proof_dir/check_scalar_budget.py" | tee "$audit_dir/scalar.log"
python3 -O "$proof_dir/check_scalar_budget.py" | tee "$audit_dir/scalar-optimized.log"
git rev-parse HEAD
git hash-object "$proof_dir/WeightedHall.lean" "$proof_dir/ActualOwnerHall.lean" "$proof_dir/ScalarBudgetBarrier.lean"
printf 'WEIGHTED_HALL_EXIT=0\n'
