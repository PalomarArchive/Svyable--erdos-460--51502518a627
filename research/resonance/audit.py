"""Replay the exact core-Lean proof scope; fail on compiler errors or forbidden axioms."""
import os, re, subprocess, hashlib
from pathlib import Path

root = Path(__file__).resolve().parents[2]
targets = [
    ("research/signed-sieve/Prefix.lean", "Erdos460.SignedSieve", [
        "positive_multiples", "abel_identity", "kernel_prefix_exact", "defect_nonneg",
        "normalized_prefix_exact", "normalized_weighted_row_nonpos"]),
    ("research/resonance/Resonance.lean", "Erdos460.Resonance", [
        "kernel_productTerms", "valid_productTerms", "mass_productTerms",
        "product_prefix_exact", "product_weighted_prefix_le",
        "overlap_mod_two_falsifier", "coprime_fixture"])
]
allowed = {"propext", "Classical.choice", "Quot.sound"}
actual_head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root, text=True).strip()
expected_head = os.environ.get("EXPECTED_HEAD", actual_head)
if actual_head != expected_head:
    raise SystemExit(f"Wrong checkout: {actual_head} != {expected_head}")
print("exact checkout:", actual_head, flush=True)
subprocess.run(["lean", "--version"], check=True, cwd=root)
env = dict(os.environ, LEAN_PATH=str(root))
for rel, namespace, names in targets:
    path = root / rel
    print(rel, hashlib.sha256(path.read_bytes()).hexdigest(), flush=True)
    if re.search(r"\b(?:sorry|admit|native_decide)\b|^\s*axiom\b", path.read_text(), re.M):
        raise SystemExit("Proof escape in " + rel)
    result = subprocess.run(["lean", "-DwarningAsError=true", "-o", str(path.with_suffix(".olean")), str(path)], cwd=root, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=180)
    print(result.stdout, end="", flush=True)
    if result.returncode:
        raise SystemExit(result.returncode)
    rows = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", result.stdout)
    expected = {namespace + "." + name for name in names}
    if len(rows) != len(expected) or {name for name, _ in rows} != expected:
        raise SystemExit("Incomplete or unexpected axiom reports: " + rel)
    for name, group in rows:
        if not {a.strip() for a in group.split(",") if a.strip()} <= allowed:
            raise SystemExit("Forbidden axioms: " + name + " " + group)
    print(f"PASS: {len(rows)} named declarations; exit 0; standard axioms only", flush=True)
print("PASS: exact-head proof-only replay", flush=True)
