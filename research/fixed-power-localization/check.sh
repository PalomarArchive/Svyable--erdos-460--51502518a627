#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
lake build Finite ErdosAverageCertificates.Certificates.PowerTail ErdosAverageCertificates.Analytic.MertensBridge
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
dir=research/fixed-power-localization
lake env lean --root="$dir" -DwarningAsError=true -o "$tmp/FixedPowerLocalCore.olean" "$dir/FixedPowerLocalCore.lean" | tee "$tmp/core.log"
LOCALIZATION_TMP="$tmp" lake env bash -c 'export LEAN_PATH="$LOCALIZATION_TMP:$LEAN_PATH"; lean --root=research/fixed-power-localization -DwarningAsError=true research/fixed-power-localization/Integration.lean' | tee "$tmp/integration.log"
python3 - "$tmp/core.log" "$tmp/integration.log" <<'PY'
import re, sys
from pathlib import Path
expected = [
    {"strict_prefix_mertens","uniform_tail_of_certificates","divergence_localization_of_certificates","weight_split","short_le_weight","primeBand_eq_sub","cutoff_properties","primeBand_bounded","tendsto_iff_short_of_tail_bound"},
    {"localization_prime_prefix","fixed_power_tail_uniform","greedy_fixed_power_iff","rough_fixed_power_iff"}
]
for path, names in zip(sys.argv[1:],expected):
    s=Path(path).read_text()
    rows=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",s,re.S)
    got={name.rsplit(".",1)[-1] for name,_ in rows}
    if got!=names or len(rows)!=len(names):
        raise SystemExit(s)
    for _,ax in rows:
        if not {x.strip() for x in ax.split(",")} <= {"propext","Classical.choice","Quot.sound"}:
            raise SystemExit(ax)
    if re.sub(r"'[^']+' depends on axioms: \[[^\]]*\]","",s,flags=re.S).strip():
        raise SystemExit(s)
print("PASS: exact imported core and integration, 13 standard-axiom audits")
PY
