"""Independent finite gcd scan for the four-q owner classification.
No assertions are relied upon, so the same checks run under python -O.
"""
from math import gcd, isqrt

def need(cond, info):
    if not cond:
        raise AssertionError(info)

def prime(p):
    return p >= 2 and all(p % k for k in range(2, isqrt(p) + 1))

def least_missing_prime(n):
    for p in range(2, n + 2):
        if prime(p) and n % p:
            return p
    raise AssertionError(("no missing prime", n))

def owner_certificate(n, q, d):
    for a in range(1, d):
        if not (a == 1 or (q <= a < 2*q and gcd(a, n) == 1)):
            continue
        if (d-a) % 2:
            continue
        g = (d-a)//2
        if g >= q and (n-a) % g == 0:
            return a, g
    return None

def run():
    tested = rejected = 0
    for n in range(8, 10001, 2):
        q = least_missing_prime(n)
        need(q >= 3 and all(gcd(k, n) > 1 for k in range(2, q)),
             ("small-cover", n, q))
        sel = [0]
        for d in range(1, min(n, 4*q+2)):
            passes = all(gcd(n-d, n-a) == 1 for a in sel)
            eligible = gcd(n-d, n) == 1
            cert = owner_certificate(n, q, d) if d > 1 and eligible else None
            if 1 < d <= 4*q and eligible:
                need((not passes) == bool(cert), ("third-window", n, q, d, cert, sel))
                if cert:
                    a, g = cert
                    need(a in sel and gcd(n-d, n-a) >= g and
                         gcd(n-d,n-a) % g == 0,
                         ("owner-not-actual", n, q, d, a, g, sel))
                tested += 1
                rejected += not passes
            if passes:
                sel.append(d)
    need(owner_certificate(14,3,11) == (5,3), "new-owner witness")
    need(owner_certificate(16,3,13) is None, "sharp boundary RHS")
    need(gcd(16-13, 16) == 1 and gcd(16-13,16-1) > 1,
         "sharp boundary real rejection")
    print(f"PASS: {tested} exact eligible decisions, {rejected} rejections, "
          "5000 even endpoints; n=14 third-window and n=16 sharp boundary")

if __name__ == '__main__':
    run()
