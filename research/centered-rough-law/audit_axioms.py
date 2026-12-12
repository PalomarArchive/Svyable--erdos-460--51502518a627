"""Fail closed: all named declarations must print; only standard axioms allowed."""
from pathlib import Path
import re
import sys

EXPECTED = ["primeCorrelation_expansion","correlationCoefficient_mass","primeCorrelation_prefix_defect","primeCorrelation_prefix_le","primeCorrelation_prefix_eq_of_primes_dvd","primeCorrelation_prefix_range_le","weighted_prime_row_nonpos","prime_offDiagonal_nonpos","roughEvent_probability","roughEvent_joint_probability","roughDensity_antitone","roughEvent_weighted_offDiagonal_nonpos","finite_centered_weighted_variance_le","exists_residue_missing_prefix","zeroResidue_atom_probability"]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
text = Path(sys.argv[1]).read_text()
if "sorryAx" in text or "error:" in text:
    raise SystemExit("FAIL: admitted theorem or Lean error in audit")
for name in EXPECTED:
    full = "Erdos460.CenteredRough." + name
    pattern = re.escape("'" + full + "'") + r" depends on axioms:\s*\[([^\]]*)\]"
    match = re.search(pattern, text, re.S)
    if match:
        actual = {a.strip() for a in match.group(1).split(",") if a.strip()}
    elif "'" + full + "' does not depend on any axioms" in text:
        actual = set()
    else:
        raise SystemExit("FAIL: missing axiom output for " + full)
    if actual - ALLOWED:
        raise SystemExit("FAIL: unexpected axioms for " + full + ": " + str(actual))
print("PASS: all " + str(len(EXPECTED)) + " named declarations; standard axioms only")
