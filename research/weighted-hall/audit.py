"""Require named transitive axiom reports; reject proof bypasses."""
from pathlib import Path
import re
import sys

source = Path("research/weighted-hall/WeightedHall.lean").read_text()
if re.search(r"\b(?:sorry|admit|axiom|unsafe)\b|native_decide", source):
    raise RuntimeError("forbidden proof declaration or bypass in source")
expected = {
    "cutCondition_iff_ticketAllocation",
    "deficitCondition_iff_reservoirAllocation",
    "deficitCondition_iff_maximumDeficit_le",
    "reservoirAllocation_iff_maximumDeficit_le",
    "optimal_reservoir_exists",
}
log = Path(sys.argv[1]).read_text()
rows = re.findall(r"'Erdos460\.WeightedHall\.(\w+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", log)
if len(rows) != len(expected) or {name for name, _ in rows} != expected:
    raise RuntimeError(("unexpected theorem audit", rows))
for name, row in rows:
    axioms = set(filter(None, (x.strip() for x in row.split(","))))
    if axioms - {"propext", "Classical.choice", "Quot.sound"}:
        raise RuntimeError((name, row))
print("PASS", len(expected), "named declarations; standard axioms only")
