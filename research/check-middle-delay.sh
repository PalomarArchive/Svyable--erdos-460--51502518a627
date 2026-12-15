#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
test "$(cat lean-toolchain)" = "leanprover/lean4:v4.36.0"
log=$(mktemp)
trap 'rm -f "$log"' EXIT
lean +leanprover/lean4:v4.36.0 -DwarningAsError=true research/MiddleDelay.lean | tee "$log"
python3 - "$log" <<'PY'
import re,sys
from pathlib import Path
prefix="Erdos460.MiddleDelay."
expected={prefix+s for s in [
 "repeated_blocker_gap","repeated_blocker_gap_odd",
 "fixed_prime_assignment_injective","distinct_blocker_of_coprime_marks",
 "cross_prime_reuse_arithmetic","distinct_hit_reuse_arithmetic","distinct_hit_reuse_scan"]}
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
python3 research/middle-delay-check.py
python3 -O research/middle-delay-check.py
