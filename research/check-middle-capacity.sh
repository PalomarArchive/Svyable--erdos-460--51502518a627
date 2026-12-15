#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
test "$(cat lean-toolchain)" = "leanprover/lean4:v4.36.0"
log=$(mktemp)
trap 'rm -f "$log"' EXIT
lean +leanprover/lean4:v4.36.0 -DwarningAsError=true research/MiddleCapacity.lean | tee "$log"
python3 - "$log" <<'PY'
import re,sys
from pathlib import Path
prefix="Erdos460.MiddleCapacity."
expected={prefix+s for s in [
 "cofactor_product_dvd","cofactor_power_budget","blocker_slot","slot_cofactor",
 "global_reuse_capacity","reuse_slots_control","cofactor_count_cap",
 "global_reuse_count","repeated_prime_invalid",
 "edge_product_dvd_half_gap","edge_power_budget","two_hop_edge_budget",
 "two_hop_count_cap","nonempty_edge_slot_support","owner_pair_gap_product",
 "edge_budget_control","cofactor_column_spacing","cofactor_column_count",
 "cofactor_large_column_simple","two_hop_product_budget","two_hop_sharp_control"]}
allowed={"propext","Classical.choice","Quot.sound"}
seen=set()
for line in Path(sys.argv[1]).read_text().splitlines():
    m=re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",line)
    if m:
        name,raw=m.groups()
        if name not in expected or name in seen or not {a.strip() for a in (raw or "").split(",") if a.strip()}<=allowed:
            raise SystemExit("FAIL unexpected theorem or axiom: "+line)
        seen.add(name)
if seen!=expected:
    raise SystemExit("FAIL missing audit targets: "+str(expected-seen))
print("PASS exact named axiom audit")
PY
python3 research/middle-capacity-check.py
python3 -O research/middle-capacity-check.py
