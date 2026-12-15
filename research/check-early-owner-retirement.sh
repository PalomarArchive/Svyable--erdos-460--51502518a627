#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
retirement_tmp=$(mktemp -d)
trap 'rm -rf "$retirement_tmp"' EXIT
retirement_toolchain=leanprover/lean4:v4.36.0
lean +"$retirement_toolchain" --version
git rev-parse HEAD
mkdir -p early-owner-evidence
python3 - <<'PY'
import re
from pathlib import Path
for name in ("AcquisitionFixedPoint", "SeedRetirement", "EarlyOwnerRetirement"):
    text = Path(f"research/{name}.lean").read_text()
    if re.search(r"\b(sorry|admit|native_decide)\b|^\s*(axiom|constant)\s", text, re.M):
        raise SystemExit(f"disallowed proof token: {name}")
print("source guard PASS")
PY
lean +"$retirement_toolchain" -DwarningAsError=true -o "$retirement_tmp/AcquisitionFixedPoint.olean" research/AcquisitionFixedPoint.lean > early-owner-evidence/acquisition.log
LEAN_PATH="$retirement_tmp" lean +"$retirement_toolchain" -DwarningAsError=true -o "$retirement_tmp/SeedRetirement.olean" research/SeedRetirement.lean > early-owner-evidence/seed.log
LEAN_PATH="$retirement_tmp" lean +"$retirement_toolchain" -DwarningAsError=true research/EarlyOwnerRetirement.lean | tee early-owner-evidence/core.log
python3 - <<'PY'
import re
from pathlib import Path
expected = set("shifted_owner_hit_card ledger_owner_hit_card shifted_owner_mass_cap owner_label_family_cap early_card_le_cost earlySupport_cost_le early_owner_mass_le_full_cost shifted_control chronology_is_required rational_row_control".split())
allowed = {"propext", "Classical.choice", "Quot.sound"}
found = set()
for path in Path("early-owner-evidence").glob("*.log"):
    text = path.read_text()
    for name, ax in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text):
        actual = {s.strip() for s in ax.split(",") if s.strip()}
        if not actual <= allowed:
            raise SystemExit((name, actual))
        if name.startswith("Erdos460.EarlyOwnerRetirement."):
            found.add(name.rsplit(".", 1)[1])
    for name in re.findall(r"'([^']+)' does not depend on any axioms", text):
        if name.startswith("Erdos460.EarlyOwnerRetirement."):
            found.add(name.rsplit(".", 1)[1])
if found != expected:
    raise SystemExit(("missing/extra audits", expected-found, found-expected))
print("10 exact named axiom audits PASS; imported audit output also checked")
PY
python3 research/check_early_owner_retirement.py | tee early-owner-evidence/python.log
python3 -O research/check_early_owner_retirement.py | tee early-owner-evidence/python-optimized.log
echo EARLY_OWNER_RETIREMENT_EXIT=0
