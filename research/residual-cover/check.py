"""Compare the exact segmented ownership census to original gcd recursion."""
from math import gcd, isqrt
from itertools import combinations
from pathlib import Path
from subprocess import check_call, check_output
from sys import argv
from tempfile import TemporaryDirectory


def require(condition):
    if not condition:
        raise AssertionError("residual cover audit failed")


def factors(x):
    j = 2
    while j * j <= x:
        if x % j == 0:
            yield j
            while x % j == 0:
                x //= j
        j += 1
    if x > 1:
        yield x


def trace(n):
    selected, rejected, owned = [], {}, {}
    D = isqrt(n - 1)
    for d in range(1, D + 1):
        if gcd(d, n) > 1:
            continue
        w = sorted({p for a in selected for p in factors(gcd(n-d, n-a))})
        if w:
            rejected[d] = w
        else:
            selected.append(d)
            for p in factors(n-d):
                require(p not in owned)
                owned[p] = d
    F = {w[0] for w in rejected.values() if len(w) == 1}
    F.update(p for p in owned if owned[p] == 1)
    rest = {d: w for d, w in rejected.items() if F.isdisjoint(w)}
    for d,w in rest.items():
        print("independent residual", d, w)
    return (D, len(selected), len(rejected), len(rest)), rest, owned


def exhaustive_covers():
    V = tuple(range(3))
    choices = [set(e) for k in range(1, 4) for e in combinations(V,k)]
    subsets = [set(e) for k in range(4) for e in combinations(V,k)]
    for mask in range(1 << len(choices)):
        rows = [e for i,e in enumerate(choices) if (mask >> i) & 1]
        for free in subsets:
            F = {next(iter(e)) for e in rows if len(e) == 1}
            C = F | free
            remaining = [e for e in rows if e.isdisjoint(C)]
            for extra in subsets:
                require(all((C|extra)&e for e in rows) ==
                        all(extra&e for e in remaining))
            if not remaining:
                require(all(len(C-free) <= len(S-free) for S in subsets
                            if all(S&e for e in rows)))


if __name__ == "__main__":
    exhaustive_covers()
    small = {2: 2, 3: 6, 5: 30, 7: 210, 11: 2310, 13: 30030,
             17: 510510, 19: 9699690, 23: 223092870}
    expected = {
        29: (80434, 5692, 7020, 0), 31: (447839, 26563, 41890, 0),
        37: (2724103, 137030, 268074, 0),
        41: (17442771, 756334, 1774498, 0),
        43: (114379899, 4343861, 11866066, 0),
    }
    if "--full" not in argv and "--through47" not in argv:
        expected.pop(43)
    if "--through47" in argv:
        expected[47] = (784149081, 26371098, 82393587, 0)
    rows = []
    for y,n in small.items():
        expected[y], rest, own = trace(n)
        rows += [(y,d,tuple((p,own[p]) for p in w)) for d,w in rest.items()]
    path = Path(__file__).with_name("replay.cpp")
    with TemporaryDirectory() as td:
        exe = td + "/census"
        check_call(["g++","-O3","-std=c++20","-Wall","-Wextra","-Werror",str(path),"-o",exe])
        output = check_output([exe,*map(str,sorted(expected))],text=True)
    got, actual = {}, []
    for line in output.splitlines():
        kind,y,d,*tail = line.split()
        if kind == "summary":
            require(int(y) not in got)
            got[int(y)] = tuple(map(int,(d,*tail)))
        elif kind == "row":
            actual.append((int(y),int(d),tuple(tuple(map(int,x.split(":"))) for x in tail)))
        else:
            raise AssertionError(line)
    require(got == expected and actual == rows)
    print(output, end="")
    print("PASS: exact row census, original gcd controls, 8192 finite cover equivalences")
