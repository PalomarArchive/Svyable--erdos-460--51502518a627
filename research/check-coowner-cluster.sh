#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cluster_lean=$(printenv COOWNER_CLUSTER_LEAN || true)
if [[ -z "$cluster_lean" ]]; then
  cluster_lean=$(elan which lean)
fi
cluster_bin="$(dirname "$cluster_lean")"
"$cluster_lean" --version | tee "$tmp/version.log"
grep -q 'version 4.36.0,' "$tmp/version.log"
git rev-parse HEAD
test "$(git hash-object research/AcquisitionFixedPoint.lean)" = 8f72fe48981c6466fd41659726ad9fea33f56ea1
python3 - <<'PY'
import re
from pathlib import Path
for path in ["research/AcquisitionFixedPoint.lean", "research/CoownerCluster.lean"]:
    content = Path(path).read_text()
    if re.search(r"\b(sorry|admit|native_decide)\b|^\s*(axiom|constant)\s", content, re.M):
        raise SystemExit("forbidden proof escape: " + path)
PY
"$cluster_lean" -j1 -DwarningAsError=true -o "$tmp/AcquisitionFixedPoint.olean" research/AcquisitionFixedPoint.lean | tee "$tmp/parent.log"
LEAN_PATH="$tmp" "$cluster_lean" -j1 -DwarningAsError=true -o "$tmp/CoownerCluster.olean" research/CoownerCluster.lean | tee "$tmp/cluster.log"
python3 - "$tmp/parent.log" "$tmp/cluster.log" <<'PY'
import re, sys
from pathlib import Path
names = set("""shadow_multiplier_coprime common_shadow_modulus_dvd_gap actual_common_modulus_dvd_gap actual_shared_gcd_dvd_gap earlier_blocker_not_dvd_multiplier earlier_shared_blocker_dvd_gap cluster_blocker_injective masked_divisor_shadow_blocker masked_shadow_blocker masked_cluster_family cluster_owner_product_cost positive_fixture_arithmetic multiplier_mismatch_boundary freshness_boundary""".split())
allowed = {"propext", "Classical.choice", "Quot.sound"}
pattern = re.compile(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")
found = []
for path in sys.argv[1:]:
    matches = list(pattern.finditer(Path(path).read_text()))
    if not matches:
        raise SystemExit(("no axiom reports", path))
    for match in matches:
        name, ax = match.groups()
        actual = {x.strip() for x in (ax or "").split(",") if x.strip()}
        if not actual <= allowed:
            raise SystemExit(("nonstandard axioms", name, actual))
        if name.startswith("Erdos460.CoownerCluster."):
            found.append(name.rsplit(".",1)[1])
if len(found) != len(names) or set(found) != names:
    raise SystemExit(("wrong named audits",found,names-set(found)))
print("14 exact named coowner-cluster audits PASS; imported reports standard only")
PY
PATH="$cluster_bin:$PATH" LEAN_PATH="$tmp" "$cluster_bin/leanchecker" -v CoownerCluster
python3 research/check_coowner_cluster.py
python3 -O research/check_coowner_cluster.py
echo "COOWNER_CLUSTER_EXIT=0"
