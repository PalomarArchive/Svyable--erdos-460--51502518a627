#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
 (cd ..; lean -DwarningAsError=true -o "$tmp/AcquisitionFixedPoint.olean" AcquisitionFixedPoint.lean) > "$tmp/parent.log"
LEAN_PATH="$tmp" lean -DwarningAsError=true -o "$tmp/WindowOwnerProduct.olean" WindowOwnerProduct.lean | tee "$tmp/audit.log"
(cd "$tmp"; LEAN_PATH="$tmp" leanchecker WindowOwnerProduct)
echo "PASS: independent leanchecker replay"
python3 - "$tmp/audit.log" <<'PY'
import re
import sys
from pathlib import Path
expected = {
    'window_blocker_exists', 'window_distinct_prime_coprime',
    'window_blocker_map', 'window_owner_gcd_capacity',
    'window_global_gcd_capacity', 'window_capacity_forces_timely',
    'prefix_capacity_forces_fresh', 'short_window_fresh_iff_prefix',
    'short_window_rejected_blocker', 'prefix_rejected_product_bound',
    'prefix_rejected_count_le', 'prefix_selected_count_lower',
    'priced_row_prefix_blocker', 'priced_rejected_product_bound',
    'priced_selected_count_lower', 'priced_window_credit_le',
    'priced_windows_credit_le', 'divergence_of_priced_windows',
    'divergence_of_fixed_grid', 'divergence_of_log_grid',
}
seen = set()
for line in Path(sys.argv[1]).read_text().splitlines():
    m = re.fullmatch(r"'Erdos460\.Acquisition\.([^']+)' depends on axioms: \[([^\]]*)\]",line)
    if not m or not set(m[2].split(", ")) <= {"propext","Quot.sound","Classical.choice"}:
        raise SystemExit("unexpected audit: "+line)
    if m[1] in seen:
        raise SystemExit("duplicate audit: "+line)
    seen.add(m[1])
if seen != expected:
    raise SystemExit("incomplete audit: "+str(expected-seen))
print("PASS: 20 declarations, standard axioms only")
PY
python3 replay.py
python3 -O replay.py
python3 priced_replay.py
python3 -O priced_replay.py
