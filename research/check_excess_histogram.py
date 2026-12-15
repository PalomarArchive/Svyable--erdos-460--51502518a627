#!/usr/bin/env python3
"""Erdos 460 primorial-middle owner histogram: exact finite computation.

Definitions (PR 43 research/Middle.md, Svyable/erdos-460,
branch research/first-escape-window-460):
  n = P(Y) = product of primes <= Y,  D = floor(sqrt(n-1)).
  Offsets a = 1..D are scanned in increasing order with initial offset 0.
  Offset a is selected iff mark n-a is coprime to n and to every earlier
  selected mark.  Equivalently gcd(a, n) = 1 (anchor condition) and no
  prime p > Y divides both n-a and an earlier selected mark n-b.
  M(Y) = sum_{selected a, Y < a <= D} 1/a.

Witness assignment (deterministic, stated exactly; this is a choice,
and every H_a / excess / histogram number below depends on it):
  For each rejected offset d in (Y, D] with gcd(d, n) = 1 (non-anchor
  rejection; anchor rejections gcd(d, n) > 1 get no witness), let the
  blocking primes be the primes p > Y with p | n-d whose owner
  a = owner(p) := the earliest selected offset with p | n-a exists
  (then a < d and p | d-a; a = 1 or Y < a < d).  A blocking prime is
  QUALIFYING for this rejection if
      p <= a * Y^2        (i.e. p / Y^2 <= a)
  and d <= p ** ((log2 log2 p) ** 4).
  Choose the SMALLEST qualifying blocking prime p and assign it to its
  owner a.  Distinct primes are counted once per owner: if the same p
  is chosen again at a later rejection it is not counted twice.
  H_a = sum of 1/p over distinct primes assigned to middle owner a
  (Y < a <= D).  Primes assigned to owner a = 1 are reported separately
  and are NOT included in sum_a H_a.
  Excess(T) = sum_{middle a} max(H_a - T/a, 0).
  T = 1 is exact (Fraction).  T = sqrt(log Y) (natural log) is reported
  only as a float approximation, labelled as such.

  The second qualifying condition is certified by an exact integer
  sufficient test: every assigned prime here satisfies p >= 13, hence
  log2 log2 p >= log2 log2 13 > 1.88 and (log2 log2 p)^4 > 12 > 6, so
  p ** ((log2 log2 p)^4) > p^6; the checker verifies p^6 >= d in
  integers for every chosen witness.  (Float evaluation is also
  recorded as a sanity margin, never as the certificate.)

Greedy implementation: prime-hit scheduling.  For each prime p with
Y < p <= D, the offsets a <= D with p | n-a are a = (n mod p) + k*p.
Scanning a = 1..D, a is blocked iff one of its hit primes already has
an owner.  For Y <= 23 the selected set is cross-checked against a
direct gcd implementation.  M(Y), sum H_a, excess(1), histogram and
heavy masses are exact Fractions (pairwise summation).

Controls: positive / falsifier / boundary, all via explicit raises
(no bare check statements anywhere, so python3 -O runs the same checks).

Usage:  python3 check_excess_histogram.py
        python3 -O check_excess_histogram.py
Writes owner_histogram_data.json and OwnerHistogram.md next to this script and prints a
summary.  Exit 0 iff every check passes.
"""

import json
import math
import os
import sys
from collections import Counter, defaultdict
from fractions import Fraction

sys.set_int_max_str_digits(1000000)

YS = [13, 19, 23, 29, 31]
HEAVY_KS = [2, 3, 5]
# Delay-ratio buckets for a/p: [lo, hi) with hi=None meaning infinity.
DELAY_BUCKETS = [
    (Fraction(0), Fraction(1, 2)),
    (Fraction(1, 2), Fraction(1)),
    (Fraction(1), Fraction(2)),
    (Fraction(2), Fraction(3)),
    (Fraction(3), Fraction(5)),
    (Fraction(5), None),
]

# Upstream PR43 research/middle.csv rows (units 1e-12, lo=floor sums,
# hi=ceil sums) for cross-checking M, h (least-blocker middle mass,
# before size restrictions) and one (owner-1 mass):
#   y: (D, count, mLo, mHi, hLo, hHi, oneLo, oneHi)
UPSTREAM = {
    13: (173, 29, 523293710420, 523293710449, 216443154874, 216443154879, 0, 0),
    19: (3114, 328, 746990356089, 746990356417, 493973658395, 493973658445,
         23944066659, 23944066661),
    23: (14936, 1289, 870798056005, 870798057294, 642382500752, 642382500920,
         34660614813, 34660614815),
    29: (80434, 5691, 965678226556, 965678232247, 829927449552, 829927450221,
         12658227848, 12658227849),
    31: (447839, 26562, 1047796219078, 1047796245640, 980384203717,
         980384206362, 0, 0),
}
UNIT = 10 ** 12


def require(cond, msg):
    if not cond:
        raise RuntimeError("CHECK FAILED: " + msg)


def primes_upto(N):
    if N < 2:
        return []
    sieve = bytearray(b"\x01") * (N + 1)
    sieve[0] = 0
    sieve[1] = 0
    for i in range(2, math.isqrt(N) + 1):
        if sieve[i]:
            step = i
            start = i * i
            sieve[start:N + 1:step] = b"\x00" * ((N - start) // step + 1)
    return [i for i in range(N + 1) if sieve[i]]


def pairwise_sum(fracs):
    """Exact sum of Fractions by pairwise (tree) addition."""
    level = list(fracs)
    if not level:
        return Fraction(0)
    while len(level) > 1:
        nxt = []
        for i in range(0, len(level) - 1, 2):
            nxt.append(level[i] + level[i + 1])
        if len(level) % 2:
            nxt.append(level[-1])
        level = nxt
    return level[0]


def decimal_str(fr, places=12):
    """Exact decimal rounding (half up) of a nonnegative Fraction."""
    require(fr >= 0, "decimal_str expects nonnegative")
    scale = 10 ** places
    q, r = divmod(fr.numerator * scale, fr.denominator)
    if 2 * r >= fr.denominator:
        q += 1
    return "%d.%0*d" % (q // scale, places, q % scale)


def frac_record(fr):
    return {
        "exact": "%d/%d" % (fr.numerator, fr.denominator),
        "decimal12": decimal_str(fr),
        "denominator_digits": len(str(fr.denominator)),
    }


def qualifying(p, a, d, Y):
    """Qualifying predicate; second clause via exact sufficient test.

    p <= a*Y^2  and  d <= p**((log2 log2 p)**4).
    For p >= 13 the exponent exceeds 6 (see module docstring), so
    p**6 >= d certifies the second clause in integers.
    """
    if p > a * Y * Y:
        return False
    if p < 13:
        # Not expected in this computation (p > Y >= 13); refuse to
        # certify rather than approximate.
        raise RuntimeError("qualifying() called with p < 13: %d" % p)
    return p ** 6 >= d


def greedy_direct(n, limit):
    """Reference greedy by direct gcd: selected offsets in 1..limit."""
    marks = [n]  # initial offset 0
    selected = []
    for a in range(1, limit + 1):
        ok = True
        for m in marks:
            if math.gcd(n - a, m) != 1:
                ok = False
                break
        if ok:
            selected.append(a)
            marks.append(n - a)
    return selected


def run_Y(Y):
    n = 1
    for p in primes_upto(Y):
        n *= p
    D = math.isqrt(n - 1)
    require(D * D <= n - 1 < (D + 1) * (D + 1), "D definition Y=%d" % Y)

    # Prime hits: hits[a] = primes p in (Y, D] with p | n-a.
    hits = [[] for _ in range(D + 1)]
    for p in primes_upto(D):
        if p <= Y:
            continue
        a = n % p
        if a == 0:
            a = p  # cannot happen for p > Y (p does not divide n)
            raise RuntimeError("p > Y divides primorial")
        while a <= D:
            hits[a].append(p)
            a += p

    owner = {}                       # prime -> earliest selected offset
    selected = []
    assigned = defaultdict(set)      # middle owner -> set of primes
    assigned_first_d = {}            # prime -> first rejection choosing it
    one_primes = set()               # primes assigned to owner 1
    least_blocker_middle = set()     # distinct least blockers, middle owners
    least_blocker_one = set()
    anchor_rejected = 0
    nonanchor_rejected = 0
    no_qualifying = 0
    chosen_differs_from_least = 0
    least_not_qualifying = 0

    for d in range(1, D + 1):
        if math.gcd(d, n) != 1:
            anchor_rejected += 1
            continue
        blockers = [p for p in hits[d] if p in owner]
        if not blockers:
            selected.append(d)
            for p in hits[d]:
                require(p not in owner,
                        "selected offset has owned hit prime Y=%d d=%d" % (Y, d))
                owner[p] = d
            continue
        # Non-anchor rejection.  d=1 is always selected, d in 2..Y is
        # anchor-rejected, so here d > Y.
        require(d > Y, "non-anchor rejection at d<=Y, Y=%d d=%d" % (Y, d))
        nonanchor_rejected += 1
        least = min(blockers)
        if owner[least] == 1:
            least_blocker_one.add(least)
        else:
            least_blocker_middle.add(least)
        qual = [p for p in blockers if qualifying(p, owner[p], d, Y)]
        if not qualifying(least, owner[least], d, Y):
            least_not_qualifying += 1
        if not qual:
            no_qualifying += 1
            continue
        p = min(qual)
        if p != least:
            chosen_differs_from_least += 1
        a = owner[p]
        require(a == 1 or Y < a < d, "owner range Y=%d" % Y)
        require((n - a) % p == 0 and (n - d) % p == 0 and (d - a) % p == 0,
                "witness divisibility Y=%d d=%d p=%d a=%d" % (Y, d, p, a))
        require(p <= d, "witness p<=d Y=%d" % Y)
        if p not in assigned_first_d:
            assigned_first_d[p] = d
        if a == 1:
            one_primes.add(p)
        else:
            assigned[a].add(p)

    middle = [a for a in selected if Y < a <= D]
    require(selected[0] == 1, "offset 1 selected Y=%d" % Y)
    require(all(a == 1 or a > Y for a in selected),
            "no selected offsets in 2..Y, Y=%d" % Y)
    require(len(middle) + 1 + anchor_rejected + nonanchor_rejected == D,
            "offset accounting Y=%d" % Y)

    # Assigned prime sets are disjoint across owners (unique owner).
    seen = set()
    for a, ps in assigned.items():
        require(not (seen & ps), "prime assigned to two owners Y=%d" % Y)
        seen |= ps
        for p in ps:
            require(owner[p] == a, "assigned prime owner mismatch Y=%d" % Y)
    require(not (seen & one_primes), "owner-1 prime also middle Y=%d" % Y)

    if Y <= 23:
        ref = greedy_direct(n, D)
        require(ref == selected,
                "direct-gcd greedy disagrees with hit scheduling Y=%d" % Y)

    M = pairwise_sum(Fraction(1, a) for a in middle)
    H = {a: pairwise_sum(Fraction(1, p) for p in assigned.get(a, ()))
         for a in middle}
    sum_H = pairwise_sum(H.values())
    one_mass = pairwise_sum(Fraction(1, p) for p in one_primes)
    excess_1 = pairwise_sum(
        max(H[a] - Fraction(1, a), Fraction(0)) for a in middle)
    # Exact excess inequality at T=1: sum H <= M + excess(1).
    require(sum_H <= M + excess_1, "excess inequality T=1 Y=%d" % Y)

    logY = math.log(Y)
    T = math.sqrt(logY)
    excess_T_float = sum(max(float(H[a]) - T / a, 0.0) for a in middle)

    # Multiplicity histogram.
    mult_hist = []
    by_m = defaultdict(list)
    for a in middle:
        by_m[len(assigned.get(a, ()))].append(a)
    for m in sorted(by_m):
        owners_m = by_m[m]
        mult_hist.append({
            "m": m,
            "owners": len(owners_m),
            "sum_inv_a": frac_record(pairwise_sum(
                Fraction(1, a) for a in owners_m)),
            "sum_H": frac_record(pairwise_sum(H[a] for a in owners_m)),
        })
    require(sum(row["owners"] for row in mult_hist) == len(middle),
            "multiplicity owners total Y=%d" % Y)

    # Delay-ratio buckets over assigned middle pairs (a, p).
    pairs = [(a, p) for a in middle for p in sorted(assigned.get(a, ()))]
    delay_hist = []
    for lo, hi in DELAY_BUCKETS:
        bucket = [(a, p) for (a, p) in pairs
                  if Fraction(a, p) >= lo and (hi is None or Fraction(a, p) < hi)]
        mass = pairwise_sum(Fraction(1, p) for (a, p) in bucket)
        delay_hist.append({
            "bucket": "[%s, %s)" % (lo, hi if hi is not None else "inf"),
            "pairs": len(bucket),
            "mass": frac_record(mass),
            "share_of_sum_H_float": (float(mass) / float(sum_H)
                                     if sum_H else 0.0),
        })
    require(sum(row["pairs"] for row in delay_hist) == len(pairs),
            "delay pairs total Y=%d" % Y)
    delay_mass_total = pairwise_sum(
        Fraction(row["mass"]["exact"]) for row in delay_hist)
    require(delay_mass_total == sum_H, "delay mass total = sum H, Y=%d" % Y)

    # Heavy mass: a > K p (strict).
    heavy = []
    prev_mass = None
    for K in HEAVY_KS:
        hp = [(a, p) for (a, p) in pairs if a > K * p]
        mass = pairwise_sum(Fraction(1, p) for (a, p) in hp)
        if prev_mass is not None:
            require(mass <= prev_mass, "heavy masses nested Y=%d" % Y)
        prev_mass = mass
        heavy.append({
            "K": K,
            "pairs": len(hp),
            "mass": frac_record(mass),
            "share_of_sum_H_float": (float(mass) / float(sum_H)
                                     if sum_H else 0.0),
        })

    # Top owners by H_a (float ranking, exact values recorded).
    ranked = sorted(middle, key=lambda a: float(H[a]), reverse=True)[:10]
    top_owners = [{
        "a": a,
        "primes": sorted(assigned.get(a, ())),
        "H_a": frac_record(H[a]),
        "a_times_H_a_float": a * float(H[a]),
        "excess_T1_contribution": frac_record(
            max(H[a] - Fraction(1, a), Fraction(0))),
    } for a in ranked]

    max_delay_pair = None
    if pairs:
        a_star, p_star = max(pairs, key=lambda ap: Fraction(ap[0], ap[1]))
        max_delay_pair = {"a": a_star, "p": p_star,
                          "a_over_p_exact": str(Fraction(a_star, p_star)),
                          "a_over_p_float": a_star / p_star}

    # Upstream cross-check (least-blocker masses before size restrictions).
    least_middle_mass = pairwise_sum(
        Fraction(1, p) for p in least_blocker_middle)
    least_one_mass = pairwise_sum(Fraction(1, p) for p in least_blocker_one)
    up = UPSTREAM[Y]
    require(D == up[0] and len(middle) == up[1],
            "upstream D/count Y=%d" % Y)
    for value, lo, hi, name in [
            (M, up[2], up[3], "M"), (least_middle_mass, up[4], up[5], "h"),
            (least_one_mass, up[6], up[7], "one")]:
        require(Fraction(lo) <= UNIT * value <= Fraction(hi),
                "upstream enclosure %s Y=%d" % (name, Y))

    result = {
        "Y": Y,
        "n_primorial": n,
        "D": D,
        "selected_middle_count": len(middle),
        "anchor_rejected_count": anchor_rejected,
        "nonanchor_rejected_count": nonanchor_rejected,
        "no_qualifying_witness_count": no_qualifying,
        "least_blocker_not_qualifying_count": least_not_qualifying,
        "chosen_differs_from_least_blocker_count": chosen_differs_from_least,
        "assigned_middle_pairs": len(pairs),
        "owners_with_positive_H": sum(1 for a in middle if H[a] > 0),
        "max_multiplicity": max((len(assigned.get(a, ())) for a in middle),
                                default=0),
        "owner1_primes": sorted(one_primes),
        "owner1_mass": frac_record(one_mass),
        "least_blocker_middle_mass": frac_record(least_middle_mass),
        "M": frac_record(M),
        "sum_H": frac_record(sum_H),
        "excess_T1": frac_record(excess_1),
        "log_Y_float": logY,
        "T_sqrt_log_Y_float": T,
        "excess_T_sqrt_log_Y_float_approx": excess_T_float,
        "sum_H_over_log_Y_float": float(sum_H) / logY,
        "excess_T1_over_log_Y_float": float(excess_1) / logY,
        "excess_T_over_log_Y_float_approx": excess_T_float / logY,
        "multiplicity_histogram": mult_hist,
        "delay_ratio_histogram": delay_hist,
        "heavy_mass": heavy,
        "top_owners_by_H": top_owners,
        "max_delay_pair": max_delay_pair,
        "selected_middle_offsets": middle,
        "assigned_pairs_a_p_first_d": [
            [a, p, assigned_first_d[p]] for (a, p) in pairs],
        "_H": H,
        "_assigned": {a: sorted(ps) for a, ps in assigned.items()},
    }
    return result


def controls(results):
    # Positive controls: small n, direct greedy.
    require(greedy_direct(8, 5) == [1, 3, 5], "n=8 selected through 5")
    require(greedy_direct(16, 5) == [1, 3, 5], "n=16 selected through 5")
    # Falsifier controls: these selections must NOT happen.
    require(5 not in greedy_direct(10, 5), "n=10 rejects offset 5")
    require(greedy_direct(10, 5) == [1, 3], "n=10 selected through 5")
    require(2 not in greedy_direct(8, 5), "n=8 rejects offset 2")
    require(4 not in greedy_direct(16, 5), "n=16 rejects offset 4")
    # Boundary controls: qualifying predicate at p = a*Y^2 (allowed)
    # and one past it (not allowed); heavy test is strict a > K p.
    require(qualifying(29 * 13 * 13, 29, 100, 13) is True,
            "qualifying boundary p = a Y^2 allowed")
    require(qualifying(29 * 13 * 13 + 1, 29, 100, 13) is False,
            "qualifying boundary p = a Y^2 + 1 rejected")
    require(not (6 > 2 * 3) and (7 > 2 * 3), "heavy boundary a = K p excluded")
    # require() itself must raise (guards survive python3 -O).
    raised = False
    try:
        require(False, "self-test")
    except RuntimeError:
        raised = True
    require(raised, "require() raises on False")

    # Y=13 owner-29 / prime-19 control.
    r13 = results[13]
    require(r13["_assigned"].get(29) == [19],
            "Y=13 owner 29 assigned primes == [19], got %s"
            % (r13["_assigned"].get(29),))
    require(r13["_H"][29] == Fraction(1, 19), "Y=13 H_29 == 1/19")
    require(r13["_H"][29] - Fraction(1, 29) == Fraction(10, 551),
            "Y=13 owner 29 excess(T=1) contribution == 10/551")
    # Boundary: D itself selected at Y=13 and included in M.
    require(r13["D"] == 173 and 173 in r13["selected_middle_offsets"],
            "Y=13 D=173 selected and included")
    require(13 not in r13["selected_middle_offsets"],
            "offset a=Y is not a middle offset")


def write_outputs(results):
    here = os.path.dirname(os.path.abspath(__file__))
    public = {}
    for Y in YS:
        r = dict(results[Y])
        r.pop("_H")
        r.pop("_assigned")
        public[str(Y)] = r
    data = {
        "definition": (
            "n=primorial(Y), D=floor(sqrt(n-1)); greedy offsets with "
            "initial offset 0; M=sum_{selected Y<a<=D} 1/a; witness: "
            "for each non-anchor rejected d in (Y,D], smallest "
            "qualifying blocking prime p (p<=owner(p)*Y^2 and "
            "d<=p**((log2 log2 p)**4), second clause certified by "
            "p>=13 and p**6>=d), assigned to owner(p)=earliest "
            "selected a with p|n-a; distinct primes once per owner; "
            "H_a=sum 1/p over primes assigned to middle owner a; "
            "excess(T)=sum_a max(H_a-T/a,0). Exact values are "
            "Fraction strings; *_float fields are approximations."
        ),
        "assignment_dependent": True,
        "upstream_cross_check": (
            "M, least-blocker middle mass h, and owner-1 mass one lie "
            "in the PR43 research/middle.csv 1e-12 enclosures for "
            "every Y here (checked in integers/Fractions)."
        ),
        "results_by_Y": public,
    }
    with open(os.path.join(here, "owner_histogram_data.json"), "w") as f:
        json.dump(data, f, indent=1, sort_keys=True)
        f.write("\n")

    lines = []
    w = lines.append
    w("# Erdős 460 primorial middle: owner histogram (exact finite computation)")
    w("")
    w("Source definitions: `Svyable/erdos-460` PR #43 `research/Middle.md`")
    w("(branch `research/first-escape-window-460`, fetched via `gh api`;")
    w("no clone). Finite computation only; no asymptotic claim.")
    w("")
    w("## Definitions and witness assignment (exact)")
    w("")
    w("- `n = P(Y)` product of primes `<= Y`; `D = floor(sqrt(n-1))`.")
    w("- Offsets `a = 1..D` scanned increasingly, initial offset `0`; `a`")
    w("  selected iff `n-a` coprime to `n` and every earlier selected mark,")
    w("  i.e. `gcd(a,n)=1` and no prime `p>Y` divides both `n-a` and an")
    w("  earlier selected mark. `M(Y) = sum_{selected, Y<a<=D} 1/a`.")
    w("- For each rejected `d` in `(Y,D]` with `gcd(d,n)=1` (anchor")
    w("  rejections `gcd(d,n)>1` get no witness), blocking primes are")
    w("  `p>Y`, `p | n-d`, with owner `a = owner(p)` = earliest selected")
    w("  offset with `p | n-a` (so `a=1` or `Y<a<d`, and `p | d-a`).")
    w("  `p` is **qualifying** if `p <= a*Y^2` and")
    w("  `d <= p**((log2 log2 p)**4)`. Choose the **smallest qualifying**")
    w("  blocking prime, assign it to its owner; distinct primes counted")
    w("  once per owner. `H_a = sum 1/p` over distinct primes assigned to")
    w("  middle owner `a`; owner-`1` mass reported separately, excluded")
    w("  from `sum H_a`. `excess(T) = sum_a max(H_a - T/a, 0)`.")
    w("- Second qualifying clause is certified in integers: assigned")
    w("  `p>=13` gives `(log2 log2 p)^4 > 12 > 6`, and the checker")
    w("  verifies `p^6 >= d` for every chosen witness.")
    w("- `T=1` excess is an exact Fraction. `T=sqrt(log Y)` (natural log)")
    w("  excess is a float approximation only, labelled `~`.")
    w("- All `H_a`, excess, histogram and heavy numbers are")
    w("  **assignment-dependent** (smallest qualifying blocker). A")
    w("  different witness choice can move mass between owners, change")
    w("  multiplicities/delays, and change excess; `M(Y)` and the")
    w("  selected set do not depend on the assignment.")
    w("")
    w("## Headline numbers")
    w("")
    w("| Y | D | middle owners | non-anchor rej. | assigned pairs |"
      " M(Y) | sum H_a | excess(1) | T=sqrt(log Y) ~ | excess(T) ~ |")
    w("|---|---|---|---|---|---|---|---|---|---|")
    for Y in YS:
        r = results[Y]
        w("| %d | %d | %d | %d | %d | %s | %s | %s | %.6f | %.12f |" % (
            Y, r["D"], r["selected_middle_count"],
            r["nonanchor_rejected_count"], r["assigned_middle_pairs"],
            r["M"]["decimal12"], r["sum_H"]["decimal12"],
            r["excess_T1"]["decimal12"], r["T_sqrt_log_Y_float"],
            r["excess_T_sqrt_log_Y_float_approx"]))
    w("")
    w("Decimals are exact Fraction values rounded to 12 places; the exact")
    w("Fractions (numerator/denominator strings) are in `owner_histogram_data.json`.")
    w("Denominator digit counts (M / sum H / excess(1)):")
    w("")
    for Y in YS:
        r = results[Y]
        w("- Y=%d: %d / %d / %d digits; owner-1 mass %s (primes %s);"
          " no-qualifying rejections %d; least blocker not qualifying %d;"
          " chosen != least blocker %d." % (
              Y, r["M"]["denominator_digits"],
              r["sum_H"]["denominator_digits"],
              r["excess_T1"]["denominator_digits"],
              r["owner1_mass"]["decimal12"], r["owner1_primes"],
              r["no_qualifying_witness_count"],
              r["least_blocker_not_qualifying_count"],
              r["chosen_differs_from_least_blocker_count"]))
    w("")
    r13 = results[13]
    w("Y=13 exact headline Fractions:")
    w("")
    w("- M(13) = `%s`" % r13["M"]["exact"])
    w("- sum H_a = `%s`" % r13["sum_H"]["exact"])
    w("- excess(1) = `%s`" % r13["excess_T1"]["exact"])
    w("- control: owner 29 assigned primes `[19]`, `H_29 = 1/19`,")
    w("  excess(1) contribution `1/19 - 1/29 = 10/551 = %s`."
      % decimal_str(Fraction(10, 551)))
    w("")
    w("Ratios to log Y (floats):")
    w("")
    w("| Y | sum H / log Y | excess(1) / log Y | excess(T) / log Y ~ |")
    w("|---|---|---|---|")
    for Y in YS:
        r = results[Y]
        w("| %d | %.6f | %.6f | %.6f |" % (
            Y, r["sum_H_over_log_Y_float"], r["excess_T1_over_log_Y_float"],
            r["excess_T_over_log_Y_float_approx"]))
    w("")
    for Y in YS:
        r = results[Y]
        w("## Y = %d (n = %d, D = %d)" % (Y, r["n_primorial"], r["D"]))
        w("")
        w("Multiplicity histogram (m = distinct assigned primes per owner):")
        w("")
        w("| m | owners | sum 1/a | sum H_a |")
        w("|---|---|---|---|")
        for row in r["multiplicity_histogram"]:
            w("| %d | %d | %s | %s |" % (
                row["m"], row["owners"], row["sum_inv_a"]["decimal12"],
                row["sum_H"]["decimal12"]))
        w("")
        w("Delay-ratio histogram over assigned middle pairs (a/p):")
        w("")
        w("| a/p bucket | pairs | mass sum 1/p | share of sum H ~ |")
        w("|---|---|---|---|")
        for row in r["delay_ratio_histogram"]:
            w("| %s | %d | %s | %.6f |" % (
                row["bucket"], row["pairs"], row["mass"]["decimal12"],
                row["share_of_sum_H_float"]))
        w("")
        w("Heavy mass (strict a > K p):")
        w("")
        w("| K | pairs | mass | share of sum H ~ |")
        w("|---|---|---|---|")
        for row in r["heavy_mass"]:
            w("| %d | %d | %s | %.6f |" % (
                row["K"], row["pairs"], row["mass"]["decimal12"],
                row["share_of_sum_H_float"]))
        w("")
        w("Top owners by H_a: " + "; ".join(
            "a=%d primes=%s H=%s aH~%.4f" % (
                t["a"], t["primes"], t["H_a"]["decimal12"],
                t["a_times_H_a_float"])
            for t in r["top_owners_by_H"][:5]) + ".")
        if r["max_delay_pair"]:
            md = r["max_delay_pair"]
            w("Max delay pair: a=%d, p=%d, a/p=%s ~ %.6f."
              % (md["a"], md["p"], md["a_over_p_exact"], md["a_over_p_float"]))
        w("")
    w("## Controls and cross-checks")
    w("")
    w("- Positive: n=8 and n=16 select exactly {1,3,5} through offset 5")
    w("  (direct gcd greedy). Y=13 owner 29 <- prime 19, H_29=1/19,")
    w("  excess(1) contribution 10/551.")
    w("- Falsifier: n=10 rejects offset 5 (selects {1,3} through 5);")
    w("  n=8 rejects 2; n=16 rejects 4.")
    w("- Boundary: qualifying allows p = a*Y^2, rejects p = a*Y^2+1;")
    w("  heavy is strict (a = K p excluded); Y=13 D=173 is selected and")
    w("  included in M; offset a=Y is not middle; D^2 <= n-1 < (D+1)^2.")
    w("- Independent greedy: for Y<=23 hit-scheduling selected set equals")
    w("  direct-gcd greedy. For every Y, M, least-blocker middle mass h,")
    w("  and owner-1 mass lie inside PR43 `research/middle.csv` 1e-12")
    w("  enclosures (exact Fraction comparison), and D / middle count")
    w("  match the CSV. Note upstream h is least-blocker mass before size")
    w("  restrictions; here the qualifying filter is reported per Y above")
    w("  (least-not-qualifying / chosen!=least counts).")
    w("- Invariants: offset accounting, assigned sets disjoint across")
    w("  owners, witness divisibility p|n-a, p|n-d, p|d-a, p<=d,")
    w("  delay-bucket mass sums exactly to sum H_a, heavy masses nested,")
    w("  sum H_a <= M + excess(1) exactly.")
    w("- No bare check statements; every check is an explicit raise, so")
    w("  `python3 -O` runs identical checks.")
    w("")
    w("## Limitations")
    w("")
    w("- Assignment-dependent: smallest qualifying blocker is one")
    w("  deterministic choice, not canonical. Excess under this assignment")
    w("  neither proves nor refutes the bounded-subsequence target;")
    w("  Middle.md's sufficient lemma needs an assignment with")
    w("  excess(sqrt(log Y)) = o(log Y) for every large Y. These five")
    w("  finite Y values are data, not asymptotics.")
    w("- Anchor rejections receive no witness (their cost is the anchor,")
    w("  not middle owners); owner-1 mass is excluded from sum H_a.")
    w("- Primes never chosen (a smaller qualifying blocker was chosen, or")
    w("  the prime's owner is 1) contribute nothing to H_a even if they")
    w("  also block rejections.")
    w("")
    w("## Reproduce")
    w("")
    w("    python3 check_excess_histogram.py")
    w("    python3 -O check_excess_histogram.py")
    w("")
    w("Regenerates `owner_histogram_data.json` (exact Fractions, selected offsets,")
    w("assigned pairs with first choosing rejection) and this file.")
    w("")
    with open(os.path.join(here, "OwnerHistogram.md"), "w") as f:
        f.write("\n".join(lines))


def main():
    results = {}
    for Y in YS:
        results[Y] = run_Y(Y)
        r = results[Y]
        print("Y=%d D=%d owners=%d M=%s sumH=%s excess1=%s "
              "excessT~%.12f assigned_pairs=%d noqual=%d" % (
                  Y, r["D"], r["selected_middle_count"],
                  r["M"]["decimal12"], r["sum_H"]["decimal12"],
                  r["excess_T1"]["decimal12"],
                  r["excess_T_sqrt_log_Y_float_approx"],
                  r["assigned_middle_pairs"],
                  r["no_qualifying_witness_count"]))
    controls(results)
    write_outputs(results)
    print("ALL CHECKS PASSED (controls + invariants + upstream enclosures)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
