"""Validate capped budgets and independently compute their owner loads."""
import argparse
from fractions import Fraction
import math
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
LEVELS=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47]
U=10**12
S=10**6

def check(ok, value):
    if not ok:
        raise ArithmeticError(value)

def primes(n):
    p=2
    while p*p<=n:
        if n%p==0:
            yield p
            while n%p==0:
                n//=p
        p+=1
    if n>1:
        yield n

def log_bounds(x):
    r=(x-1)/(x+1)
    a=2*sum(r**(2*i+1)/(2*i+1) for i in range(32))
    return a,a+2*r**65/(65*(1-r*r))

def tariff(y,t):
    k=y.bit_length()-1
    lo,hi=log_bounds(Fraction(y,2**k))
    l2,h2=log_bounds(Fraction(2))
    check(Fraction(t,S)**2<=lo+k*l2<=hi+k*h2<Fraction(t+1,S)**2,(y,t))

def brute(n,y,D,t):
    selected=[0]
    choices=[{}, {}, {}]
    for d in range(1,D+1):
        if math.gcd(n-d,n)!=1:
            continue
        blockers=sorted((p,a) for a in selected[1:] for p in primes(math.gcd(n-d,n-a)))
        if not blockers:
            selected.append(d)
            continue
        sets=(blockers if len(blockers)==1 else [],blockers[:1],blockers)
        for wallet, rows in zip(choices,sets,strict=True):
            for p,a in rows:
                if a>y and p<=a*y*y:
                    wallet.setdefault(a,set()).add(p)
    def clipped(wallet):
        lo,hi=0,0
        for a,ps in wallet.items():
            lo+=min(t*S//a,sum(U//p for p in ps))
            hi+=min(-(-(t+1)*S//a),sum(-(-U//p) for p in ps))
        return [lo,hi]
    gross=[sum(U//p for ps in choices[1].values() for p in ps),
           sum(-(-U//p) for ps in choices[1].values() for p in ps)]
    return gross+[x for w in choices for x in clipped(w)]

def lean():
    path=HERE/"ClippedMass.lean"
    ids=set(re.findall(rb"^#print axioms (\S+)",path.read_bytes(),re.M))
    check(len(ids)==7,ids)
    allowed={b"propext",b"Classical.choice",b"Quot.sound"}
    with TemporaryDirectory() as d:
        (Path(d)/path.name).write_bytes(path.read_bytes())
        out=subprocess.check_output(["lean","-DwarningAsError=true","-o","ClippedMass.olean",path.name],cwd=d)
        found=set()
        for l in out.splitlines():
            m=re.fullmatch(rb"'([^']+)' (does not depend on any axioms|depends on axioms: \[(.*)\])",l)
            check(m is not None,l)
            found.add(m[1])
            check(not m[3] or set(m[3].split(b", "))<=allowed,l)
        check(found==ids,found)
        subprocess.run(["leanchecker","ClippedMass"],cwd=d,env={**os.environ,"LEAN_PATH":d},check=True)
        print(out.decode(),end="")

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--full",action="store_true")
    ap.add_argument("--lean",action="store_true")
    args=ap.parse_args()
    scan=HERE/"clip_hist.cpp"
    tariffs=[int(x) for x in re.search(r"tariff\[\] = \{([^}]+)\}",scan.read_text())[1].split(",")]
    for y,t in zip(LEVELS,tariffs,strict=True):
        tariff(y,t)
    cap=47 if args.full else 23
    want=1+3*sum(y<=cap for y in LEVELS)
    with TemporaryDirectory() as d:
        exe=Path(d)/"replay"
        subprocess.run(["g++","-std=c++17","-O3","-Wall","-Wextra","-Werror",scan,"-o",exe],check=True)
        out=subprocess.check_output([exe,str(cap)],text=True).splitlines()
    check(out==(HERE/"clipped.csv").read_text().splitlines()[:want],"census mismatch")
    n=1
    for i,(row,_,cl) in enumerate(zip(out[1::3],out[2::3],out[3::3],strict=True)):
        y,D,_,mlo,mhi,*_=map(int,row.split(","))
        n*=y
        z=list(map(int,cl.split(",")[2:]))
        check(D**2<n<=(D+1)**2,(n,D))
        check(z[2]<=z[4]<=z[6] and z[3]<=z[5]<=z[7],("nested",y,z))
        check(z[6]*S<=(tariffs[i]+1)*mhi,("middle budget",y,z))
        if y<=23:
            check(z==brute(n,y,D,tariffs[i]),("gcd replay",y,z))
    if args.lean:
        lean()
    print(f"Exact clipped census through Y={cap}; independent gcd replay through Y=23.")

if __name__=="__main__":
    main()
