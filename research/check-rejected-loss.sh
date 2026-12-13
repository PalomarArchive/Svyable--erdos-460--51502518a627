#!/usr/bin/env bash
# Run via lake env bash research/check-rejected-loss.sh after fetching Mathlib.
set -euo pipefail
cd "$(dirname "$0")/.."
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/research"
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
lean --version | tee "$out/version"
grep -Fq 'version 4.36.0,' "$out/version"
modules=(AcquisitionFixedPoint DyadicToll PackedChallenge PrimePressure PressureWitness UnboundedRejectedLoss GenuineGap GreedyExchange UnboundedCompatibleLoss PolylogExchange PrimeTail)
for m in "${modules[@]}"; do
  src="research/$m.lean"
  if grep -nE '\b(sorry|admit|axiom|sorryAx|native_decide|unsafe|implemented_by|extern)\b' "$src"; then
    exit 1
  fi
  lean -DwarningAsError=true -o "$out/research/$m.olean" "$src" | tee -a "$out/log"
done
python3 - "$out/log" "${modules[@]}" <<'PY'
import pathlib, re, sys
log = pathlib.Path(sys.argv[1]).read_text()
rows = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log)
expected = [name for m in sys.argv[2:] for name in re.findall(
    r'^#print axioms (\S+)', pathlib.Path(f'research/{m}.lean').read_text(), re.M)]
if sorted(n.split('.')[-1] for n in expected) != sorted(n.split('.')[-1] for n,_ in rows):
    raise SystemExit("incomplete axiom audit")
for name, ax in rows:
    if set(map(str.strip,ax.split(','))) - {'propext','choice','Classical.choice','Quot.sound'}:
        raise SystemExit(f'unexpected axioms in {name}: {ax}')
for theorem in ('excluded', 'exclusive', 'persistent', 'unbounded_rejected_loss'):
    if 'Erdos460.Packed.Rejected.' + theorem not in dict(rows):
        raise SystemExit(f'missing theorem {theorem}')
for theorem in ('genuine_exchange', 'unbounded_greedy_gap', 'no_uniform_cap', 'near_optimal_obstruction',
                'Window.product_bound', 'Window.prefix_bound', 'Window.polylog', 'slow_exchange', 'prefix_separation',
                'composite_labels', 'missing_owner', 'missing_count', 'prime_sandwich',
                'small_prime_count', 'subroot_transfer', 'truncate_at_subroot', 'two_sided_exchange'):
    if 'Erdos460.Packed.Exchange.' + theorem not in dict(rows):
        raise SystemExit(f'missing theorem {theorem}')
print(len(rows), 'declarations audited')
PY
python3 -O research/replay_rejected_loss.py
python3 -O research/replay_greedy_exchange.py
python3 -O research/replay_prime_tail.py
