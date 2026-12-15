"""Reject missing theorem audits and every nonstandard transitive axiom."""
import re
import sys
from pathlib import Path

expected = {
    "Erdos460.CenteredBracketing." + name
    for name in (
        "mean_sq_sub", "variance_nonneg", "mean_sq_sub_eq_variance",
        "square_le_endpoint_squares", "variance_le_endpoint_mean_product",
        "variance_le_endpoint_variances", "variance_le_endpoint_bounds",
        "variance_le_common_endpoint_bound", "two_point_probability",
        "two_point_bracket", "two_point_moments", "two_point_sharp",
        "coefficient_half_necessary",
    )
} | {
    "Erdos460.ExactSieveRows." + name
    for name in (
        "divisor_expansion_row", "divisor_row_budget", "normalized_row_nonpos",
        "changing_spectrum_offDiagonal_nonpos", "variance_le_diagonal_of_expansion",
        "local_factor_unit_mass", "local_factor_nonneg",
    )
}
text = "\n".join(Path(path).read_text() for path in sys.argv[1:])
found = {}
for name, axioms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text):
    found[name] = {a.strip() for a in axioms.split(",") if a.strip()}
for name in re.findall(r"'([^']+)' does not depend on any axioms", text):
    found[name] = set()
missing = expected - found.keys()
if missing:
    raise SystemExit("Missing axiom audits: " + ", ".join(sorted(missing)))
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name in sorted(expected):
    extra = found[name] - allowed
    if extra:
        raise SystemExit(name + ": disallowed axioms " + repr(extra))
print("PASS:", len(expected), "named declarations; only standard Lean axioms")
