"""Exact-head standalone core Lean replay for the cyclic cone theorem."""
import hashlib
import os
import re
import subprocess
from pathlib import Path

root = Path(__file__).resolve().parents[2]
head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root, text=True).strip()
if head != os.environ.get("EXPECTED_HEAD", head):
    raise SystemExit("wrong checkout")
print("exact checkout:", head, flush=True)
subprocess.run(["lean", "--version"], check=True)
source = root / "research/cone-witness/ConeWitness.lean"
print("source SHA256:", hashlib.sha256(source.read_bytes()).hexdigest(), flush=True)
if re.search(r"\b(?:sorry|admit|native_decide)\b|^\s*axiom\b", source.read_text(), re.M):
    raise SystemExit("proof admission or forbidden computation")
r = subprocess.run(["lean", "-DwarningAsError=true", str(source)], cwd=root, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=180)
print(r.stdout, end="", flush=True)
if r.returncode:
    raise SystemExit(r.returncode)
names = ["root_cone_lower", "ramp_sum", "reverse_ramp_sum", "cycle_zero_cone",
         "moments_identity", "cyclic_moment_zero_free", "window_shift", "sliding_moment_zero_free",
         "wheel30_moments", "wheel30_eight_zero_free", "cycle_zero_cone_one_sided",
         "nested_window_rise", "nested_window_period", "nested_moment_zero_free"]
expected = {"Erdos460.ConeWitness." + n for n in names}
rows = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", r.stdout)
if len(rows) != len(expected) or {n for n, _ in rows} != expected:
    raise SystemExit("incomplete axiom audit")
for name, group in rows:
    if not {a.strip() for a in group.split(",") if a.strip()} <= {"propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit("forbidden axioms: " + name)
print("PASS: 14 named declarations, exit 0, exact head, standard axioms only")
