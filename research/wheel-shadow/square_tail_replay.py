#!/usr/bin/env python3
"""Actual-integer gcd replay of quadratic completions; huge endpoints use finite prefixes."""
from fractions import Fraction
from math import factorial, gcd, isqrt, prod
import json


def require(ok, detail):
    if not ok:
        raise AssertionError(detail)


def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


def scan(n, cutoff):
    selected, blocked = [], {}
    for a in range(min(cutoff + 1, n)):
        witnesses = [(c, gcd(n-a, n-c)) for c in selected]
        witnesses = [(c,g) for c,g in witnesses if g > 1]
        if witnesses:
            blocked[a] = witnesses
        else:
            selected.append(a)
    return selected, blocked


EXPECTED = {
    (3,3): [0,1,3],
    (3,20): [0,1,3,5,7,9,19],
    (3,40): [0,1,3,5,7,9,19,21,25,27,31,37,39],
    (3,80): [0,1,3,5,7,9,19,21,25,27,31,37,39,45,49,51,55,61,67,69,75,79],
    (4,400): [0,1,3,5,7,9,15,19,21,25,27,31,39,45,49,55,57,61,67,69,75,81,85,91,97,99,105,109,115,127,129,259,265,267,277,279,285,291,295,301,307,309,319,321,325,327,339,351,355,357,361,367,369,379,385,391,397,399],
}


def completions():
    results = []
    for (M,L), expected in EXPECTED.items():
        Q = prod(i for i in range(1,M+1) if i % 3)
        s = 2*Q*Q
        n = 2*(Q+factorial(L))**2
        require(L >= max(M,3), ('fixture assumptions',M,L))
        require(max(L,s) < n, ('strict boundary',M,L))
        selected, blocked = scan(n,max(L,s))
        actual = [a for a in selected if a <= L]
        require(actual == expected, ('exact prefix',M,L,actual))
        require(n % 3 == 2, ('mod3',M,L))
        require(all(n % q == 0 for q in range(2,M+1) if prime(q) and q != 3), ('mask',M,L))
        require(all((n-s) % q == 0 for q in range(2,L+1) if prime(q)), ('wheel',M,L))
        require(s not in selected and (0,gcd(n,n-s)) in blocked[s], ('shift blocked',M,L))
        powers, a = [0], 1
        while a <= M:
            powers.append(a)
            a *= 3
        require([a for a in actual if a <= M] == powers, ('smooth prefix',M,L))
        mass = sum((Fraction(1,a) for a in actual if 0 < a <= M),Fraction())
        require(mass < Fraction(3,2), ('prefix weight',M,L))
        forced = [s+p for p in range(s+1,max(s+1,L-s+1)) if prime(p)]
        require(all(a in actual for a in forced), ('forced primes',M,L))
        require(all(M < a < n for a in forced), ('actual tail',M,L))
        # Separate signed-prefix identity; primary scan uses actual full n.
        first, _ = scan(s,min(L,s-1))
        signed = first + ([s+1] if s+1 <= L else []) + forced
        require(actual == signed, ('signed identity',M,L))
        results.append(dict(M=M,L=L,Q=Q,s=s,n_digits=len(str(n)),selected=actual,
                            forced_prime_offsets=forced,prefix_mass=str(mass),
                            forced_mass=str(sum((Fraction(1,a) for a in forced),Fraction()))))
    return results


def first_counterexample(dropped, positive_shift=False, limit=40):
    for n in range(2,limit+1):
        selected, blocked = scan(n,n-1)
        chosen = set(selected)
        for s in range(1 if positive_shift else 0,n):
            for p in range(1,n-s):
                L = s+p
                hypotheses = dict(shift=s not in chosen, strict=s < p, prime=prime(p),
                    wheel=all((n-s) % q == 0 for q in range(2,L+1) if prime(q)))
                if hypotheses[dropped] or L in chosen:
                    continue
                if any(not v for k,v in hypotheses.items() if k != dropped):
                    continue
                return dict(dropped=dropped,positive_shift=positive_shift,n=n,s=s,p=p,L=L,
                            selected=selected,blockers=blocked[L],hypotheses=hypotheses)
    raise AssertionError(('counterexample missing',dropped,positive_shift))


def missing_hypotheses():
    cases = [('shift',False,(4,0,2,2)), ('shift',True,(7,1,2,3)),
             ('strict',False,(8,2,2,4)), ('prime',False,(32,2,4,6)),
             ('wheel',False,(10,2,3,5))]
    result = []
    for dropped, positive_shift, expected in cases:
        row = first_counterexample(dropped,positive_shift)
        require(tuple(row[k] for k in ('n','s','p','L')) == expected, ('smallest',row,expected))
        result.append(row)
    return result


def perturbation():
    M,L,Q,s,p = 3,40,2,8,17
    n = 2*(Q+3+factorial(L))**2
    selected, blocked = scan(n,L)
    require(n % 2 == 0 and n % 3 == 2, 'perturbation preserves mask')
    require([a for a in selected if a <= M] == [0,1,3], 'perturbation preserves prefix')
    require(prime(p) and s < p and s+p <= L and s not in selected, 'other hypotheses')
    require(s+p not in selected and blocked[s+p] == [(0,25)], 'old shift law fails')
    require((n-s) % 5 != 0, 'wheel specifically fails at5')
    return dict(M=M,L=L,old_s=s,root_delta=3,p=p,target=s+p,selected=selected,blockers=blocked[s+p])


def small_full_sum():
    chosen, _ = scan(8,7)
    require(chosen == [0,1,3,5,7], 'n8 full history')
    full = sum((Fraction(1,a) for a in chosen if a),Fraction())
    require(full == Fraction(176,105) and full > Fraction(3,2), 'n8 full mass')
    require([a for a in chosen if a <= 3] == [0,1,3], 'n8 mask prefix')
    return dict(n=8,selected=chosen,full_mass=str(full),prefix_mass='4/3')



def locked_gate_controls():
    rows = []
    for M in (1,2,3):
        Q = prod(i for i in range(1,M+1) if i % 3)
        s = 2*Q*Q
        n = 2*((3*M+1)*Q)**2
        period = n-s
        require(period == s*(3*M)*(3*M+2), ('locked factorization',M))
        eligible = [
            p for p in range(s+1,n-s)
            if prime(p) and all(period % q == 0
                               for q in range(2,s+p+1) if prime(q))
        ]
        require(eligible == ([3] if M == 1 else []), ('gate boundary',M,eligible))
        chosen, _ = scan(n,19)
        if M == 1:
            require(5 in chosen, 'M1 gate positive selection')
        else:
            require(19 in chosen, ('certificate absence is not nonselection',M))
        rows.append(dict(M=M,n=n,s=s,period=period,eligible_primes=eligible,
                         selected_through_19=chosen))
    return rows


def main():
    out = dict(completions=completions(),missing_hypotheses=missing_hypotheses(),
               root_perturbation=perturbation(),small_full_sum=small_full_sum(),
               locked_gate_controls=locked_gate_controls())
    print(json.dumps(out,sort_keys=True,indent=2))
    print('QUADRATIC_COMPLETION_REPLAY_PASS')


if __name__ == '__main__':
    main()

