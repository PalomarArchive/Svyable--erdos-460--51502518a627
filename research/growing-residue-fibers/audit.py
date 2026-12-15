"""Audit the named Lean declarations and prohibit proof escape hatches."""
from pathlib import Path
import hashlib
import re
import sys

def require(ok, message):
    if not ok:
        raise RuntimeError(message)

source = Path(__file__).with_name("StridedCovariance.lean")
text = source.read_text()
require(not re.search(r"\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|unsafe)\b", text, re.M),
        "untrusted declaration or proof escape found")
names = """effective_pos stride_dvd_iff hitCount_eq_div count_defect residual_prefix
row_prefix row_prefix_nonpos weighted_prefix_nonpos weighted_row_nonpos
effective_eq_of_coprime incorrect_centering_falsifier nonzero_defect_control""".split()
expected = {"Erdos460.StridedCovariance." + name for name in names}
log = Path(sys.argv[1]).read_text()
records = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", log)
require(len(records) == len(expected), f"expected {len(expected)} audits, got {len(records)}")
require({name for name, _ in records} == expected, "missing or unexpected audited declaration")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, axioms in records:
    actual = {item.strip() for item in axioms.split(",") if item.strip()}
    require(actual <= allowed, f"{name}: nonstandard axioms {actual - allowed}")
print(f"PASS: {len(expected)} named declarations; standard axioms only")
print("source_sha256=" + hashlib.sha256(source.read_bytes()).hexdigest())
