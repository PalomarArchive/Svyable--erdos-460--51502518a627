"""Require the exact named theorem audit and only Lean's standard axioms."""
from pathlib import Path
import re
import sys
s = Path(sys.argv[1]).read_text()
expected = {
    "rejected_predecessor", "cofactor_shadow", "lifted_shadow",
    "lifted_shadow_exclusion", "lifted_shadow_no_collision",
    "lifted_grid_injection", "lifted_grid_capacity", "lifted_point_blocker",
    "short_block_no_collision", "lifted_points_capacity", "scan_fake_control",
    "falsifier_gcds", "positive_grid_gcds", "fake_shadow_impossible",
    "scan_boundary", "scan_falsifier", "scan_positive",
}
rows = re.findall(r"'Erdos460\.BackwardCofactor\.(\w+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", s)
if len(rows) != len(expected) or {name for name, _ in rows} != expected:
    raise RuntimeError(s)
for name, row in rows:
    if set(filter(None, (x.strip() for x in row.split(",")))) - {"propext", "Classical.choice", "Quot.sound"}:
        raise RuntimeError((name,row))
print("PASS 17 declarations; standard axioms only")
