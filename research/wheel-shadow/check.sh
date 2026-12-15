#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
pin=$(cat lean-toolchain)
if [[ -n "${ERDOS460_LEAN_BIN:-}" ]]; then
  lean_cmd=("$ERDOS460_LEAN_BIN")
else
  lean_cmd=(elan run "$pin" lean)
fi
version=$("${lean_cmd[@]}" --version)
printf '%s\n' "$version"
expected_version="${pin##*:v}"
[[ "$version" == "Lean (version $expected_version,"* ]] || { echo 'Lean version differs from pin' >&2; exit 1; }
"${lean_cmd[@]}" -DwarningAsError=true -o "$work/AcquisitionFixedPoint.olean" research/AcquisitionFixedPoint.lean > "$work/base.log"
LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}" "${lean_cmd[@]}" -DwarningAsError=true -o "$work/WheelShadow.olean" research/wheel-shadow/WheelShadow.lean | tee "$work/wheel.log"
LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}" "${lean_cmd[@]}" -DwarningAsError=true -o "$work/SquareTailCompletion.olean" research/wheel-shadow/SquareTailCompletion.lean | tee "$work/square.log"
LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}" "${lean_cmd[@]}" -DwarningAsError=true -o "$work/LockedGateObstruction.olean" research/wheel-shadow/LockedGateObstruction.lean | tee "$work/gate.log"
python3 - "$work/wheel.log" "$work/square.log" "$work/gate.log" "$work/base.log" <<'PY'
import re, sys
from pathlib import Path
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
for f in sys.argv[1:]:
    s = Path(f).read_text()
    for axioms in re.findall(r'depends on axioms: \[([^\]]*)\]', s):
        if not {x.strip() for x in axioms.split(',') if x.strip()} <= allowed:
            raise SystemExit('unexpected axioms: ' + axioms)
    if 'sorryAx' in s:
        raise SystemExit('unexpected admission')
audits = [
    ('WheelShadow.lean', '', sys.argv[1], {
        'backward_shadow', 'wheel_shadow', 'wheel_shadow_gap',
        'contracted_no_shared_prime', 'wheel_shadow_separation',
        'wheel_remainder_exclusion', 'wheel_stride_injection',
        'wheel_stride_prefix', 'mask_no_early_three',
        'mask_witness_is_anchor', 'mask_prefix_smooth',
        'threeFreeProduct_spec', 'locked_endpoint_spec',
        'prime_has_owner', 'locked_anchor_sweep'}),
    ('SquareTailCompletion.lean', 'SquareTail.', sys.argv[2], {
        'prime_tail_forced', 'fullProduct_spec', 'fullProduct_ge',
        'base_pos', 'base_ge_M', 'endpoint_gt', 'endpoint_base_gt',
        'endpoint_mod', 'endpoint_mod_prime', 'dvd_sub_of_mod_eq',
        'endpoint_period', 'base_mod_three', 'endpoint_mod_three',
        'endpoint_mask', 'square_completion_spec', 'square_completion_prefix',
        'square_shift_rejected', 'square_prime_forced', 'square_tail_forced'}),
    ('LockedGateObstruction.lean', 'SquareTail.', sys.argv[3], {
        'locked_period_factor', 'prime_coprime_smaller', 'prime_above_period_factors',
        'threeFreeProduct_near', 'locked_period_factor_bound', 'locked_natural_gate_absent'}),
]
for filename, namespace, log, expected in audits:
    pattern = (r"'Erdos460\.Acquisition\." + re.escape(namespace)
               + r"(\w+)' (?:depends on axioms|does not depend on any axioms)")
    seen = set(re.findall(pattern, Path(log).read_text()))
    if seen != expected:
        raise SystemExit(f'{filename}: audit name mismatch: {seen ^ expected}')
    source = Path('research/wheel-shadow', filename).read_text()
    if re.search(r'\b(?:sorry|admit)\b|^\s*axiom\b', source, re.M):
        raise SystemExit('admission or custom axiom in ' + filename)
    print(f'{filename}: {len(expected)} named audits; standard axioms only')
PY
python3 research/wheel-shadow/replay.py
python3 -O research/wheel-shadow/replay.py
python3 research/wheel-shadow/square_tail_replay.py
python3 -O research/wheel-shadow/square_tail_replay.py
