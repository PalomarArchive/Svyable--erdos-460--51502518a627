#!/usr/bin/env python3
"""Audit this exact finite research boundary, including negative controls."""
from pathlib import Path
import hashlib
import re
import sys

EXPECTED_BY_MODULE = {
  "WeightedHall": [
    "cutCondition_iff_ticketAllocation",
    "deficitCondition_iff_reservoirAllocation",
    "deficitCondition_iff_maximumDeficit_le",
    "reservoirAllocation_iff_maximumDeficit_le",
    "optimal_reservoir_exists",
    "overflow_le_bad",
    "fullAllocation_of_reservoirAllocation",
    "deficitCondition_of_fullAllocation",
    "fullAllocation_iff_maximumDeficit_le",
    "optimal_fullAllocation_exists",
    "n11_maximumDeficit",
    "n11_singleton_and_total_cuts",
    "n11_deficient_cut",
    "split_row_control",
    "no_owner_deficit_control",
    "no_owner_prevents_full",
    "zero_demand_control",
    "deficitCondition_iff_trappedCondition",
    "trappedCondition_iff_trappedMaximumDeficit_le",
    "maximumDeficit_eq_trappedMaximumDeficit",
    "fullAllocation_iff_trappedMaximumDeficit_le"
  ],
  "ActualOwnerHall": [
    "actualNeighborhood_iff_gcd",
    "actualNeighborhood_nonempty",
    "actual_fullAllocation_iff",
    "actual_optimal_allocation",
    "actual_fullAllocation_trapped_iff",
    "n11_greedy",
    "n11_complete_graph",
    "n11_rows_are_all_seedfree_rejections",
    "n11_graph_transport",
    "n11_exact_scaling"
  ],
  "ScalarBudgetBarrier": [
    "greedy_one",
    "one_mem_support",
    "greedy_cost_ge_one",
    "ledger_cost_ge_one",
    "scalar_budget",
    "unit_feasible",
    "conic_budget",
    "conic_unit_feasible",
    "no_strict_scalar_separation",
    "no_strict_conic_separation",
    "actual_scalar_budget",
    "actual_conic_budget",
    "distinct_positive_card",
    "actual_point_budget",
    "positive_control",
    "boundary_control",
    "hypothesis_falsifiers",
    "nonnegative_coefficients_required"
  ]
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED = {f"Erdos460.{m}.{n}" for m, names in EXPECTED_BY_MODULE.items() for n in names}
PATTERN = r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"

def check(log):
    rows = re.findall(PATTERN, log)
    if len(rows) != len(EXPECTED) or {name for name, _ in rows} != EXPECTED:
        raise RuntimeError(("missing, duplicated, or unexpected report", rows))
    for name, row in rows:
        used = {x.strip() for x in row.split(",") if x.strip()}
        if used - ALLOWED:
            raise RuntimeError((name, used - ALLOWED))

def source_guard(path):
    source = path.read_text()
    source = re.sub(r"/-.*?-/", "", source, flags=re.S)
    source = re.sub(r"--[^\n]*", "", source)
    if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b", source):
        raise RuntimeError(("forbidden proof token", str(path)))

def main():
    root = Path(__file__).resolve().parents[2]
    for module in EXPECTED_BY_MODULE:
        source_guard(root / "research" / "weighted-hall" / (module + ".lean"))
    core = root / "research" / "AcquisitionFixedPoint.lean"
    source_guard(core)
    raw = core.read_bytes()
    digest = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
    if digest != "8f72fe48981c6466fd41659726ad9fea33f56ea1":
        raise RuntimeError(("core source pin changed", digest))
    log = Path(sys.argv[1]).read_text()
    check(log)
    for bad in (log + log, log.replace("propext", "customAxiom", 1),
                log.replace("Erdos460.WeightedHall.cutCondition_iff_ticketAllocation",
                            "missing_declaration", 1)):
        try:
            check(bad)
        except RuntimeError:
            continue
        raise RuntimeError("negative audit control accepted")
    print(f"PASS {len(EXPECTED)} named declarations; standard axioms; pinned core; 3 negative audits")

if __name__ == "__main__":
    main()
