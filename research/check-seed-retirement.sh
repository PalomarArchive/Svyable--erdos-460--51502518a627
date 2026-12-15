#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
toolchain=leanprover/lean4:v4.36.0
lean +"$toolchain" --version
git rev-parse HEAD
for src in research/AcquisitionFixedPoint.lean research/SeedRetirement.lean; do
  if grep -En '(^|[^[:alnum:]_])(sorry|admit|native_decide)([^[:alnum:]_]|$)|^[[:space:]]*(axiom|constant)[[:space:]]' "$src"; then
    exit 1
  fi
done
lean +"$toolchain" -DwarningAsError=true -o "$tmp/AcquisitionFixedPoint.olean" research/AcquisitionFixedPoint.lean > "$tmp/parent.log"
LEAN_PATH="$tmp" lean +"$toolchain" -DwarningAsError=true -o "$tmp/SeedRetirement.olean" research/SeedRetirement.lean | tee "$tmp/core.log"
python3 - "$tmp/core.log" "$tmp/parent.log" <<'PY'
import re,sys
from pathlib import Path
names=set("distinct_positive_family positive_pool_pays_slots hit_factor prime_coprime_distinct cofactor_seed_or_positive same_prime_two_slots_impossible chronological_slot_floor suffix_card chronological_window_card seed_hit_card weighted_card_cap weighted_seed_capacity residual_deficit".split())
allowed={"propext","Classical.choice","Quot.sound"}
for i,path in enumerate(sys.argv[1:]):
    log=Path(path).read_text()
    found=set()
    for name, ax in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",log):
        actual={s.strip() for s in ax.split(",") if s.strip()}
        if not actual<=allowed: raise SystemExit((name,actual))
        if name.startswith("Erdos460.SeedRetirement."):
            found.add(name.rsplit(".",1)[1])
    if i==0 and found!=names: raise SystemExit(("missing/extra core audits",names-found,found-names))
print("13 exact named core axiom audits PASS; parent axiom output audited")
PY
python3 research/check_seed_retirement.py
python3 -O research/check_seed_retirement.py
echo "SEED_RETIREMENT_EXIT=0"
