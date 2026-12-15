"""Independent gcd replay for signed-wheel tail classification."""
from math import gcd, isqrt, prod
from fractions import Fraction


def require(ok, detail):
    if not ok:
        raise AssertionError(detail)


def prime(p):
    return p >= 2 and all(p % k for k in range(2, isqrt(p)+1))


def greedy(n, D):
    out = [0]
    for d in range(1, min(D, n-1)+1):
        if all(gcd(n-d, n-a)==1 for a in out):
            out.append(d)
    return set(out[1:])


def run():
    cases = positive = negative = null = rough = 0
    for Y in range(2, 85):
        P = prod(p for p in range(2,Y+1) if prime(p))
        for factor in (1,2,5,13):
            M = factor*P
            if M<=Y:
                continue
            for s in range(-min(Y-1,12), min(Y,12)+1):
                n = M+s
                D = Y if s>=0 else Y+s
                S = greedy(n,D)
                cases += 1
                if s == 0:
                    require(S == {1}, (M,Y,s,S))
                    null += 1
                elif s == 1:
                    require(S == {1,2}, (M,Y,s,S))
                    null += 1
                elif s >= 2:
                    for d in range(2*s+1,Y+1):
                        require((d in S)==prime(d-s), (M,Y,s,d,S))
                        positive += 1
                    for d in range(s+2,Y+1):
                        require(any(prime(q) and (n-d)%q==0 for q in range(2,d+1)),
                                ("rough tail",M,Y,s,d))
                        rough += 1
                    tail = [p for p in range(s+1,Y-s+1) if prime(p)]
                    require(all(s+p in S for p in tail), ("forced",M,Y,s))
                    require(sum((Fraction(1,p) for p in tail), Fraction())/2
                            <= sum((Fraction(1,d) for d in S), Fraction()),
                            ("weight", M,Y,s))
                else:
                    t = -s
                    for d in range(1,D+1):
                        if t*t < t+d:
                            require((d in S)==prime(t+d), (M,Y,s,d,S))
                            negative += 1
                    tail = [p for p in range(t+1,Y+1) if prime(p)]
                    require(all(p-t in S for p in tail), ("forced",M,Y,s))
                    require(all(not any(prime(q) and (n-(p-t))%q==0
                                        for q in range(2,p-t+1)) for p in tail),
                            ("negative rough",M,Y,s))
                    require(sum((Fraction(1,p) for p in tail), Fraction())
                            <= sum((Fraction(1,d) for d in S), Fraction()),
                            ("weight",M,Y,s))
    require(positive>0 and negative>0 and null>0, "missing controls")
    print(f"PASS {cases} prefixes; {positive} positive-tail decisions; "
          f"{negative} negative-tail decisions; {null} zero/unit controls; "
          f"{rough} empty-rough-tail checks")


if __name__ == "__main__":
    run()
