"""Exact dyadic shells at a single endpoint, not averages over endpoints."""
import argparse
from collections import defaultdict
from itertools import product
import math
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"clipped-mass"))
from check_clipped import check, primes, tariff, LEVELS, U

def independent(n,y,D):
    chosen=[0]
    wallets=[defaultdict(set) for _ in range(3)]
    for d in range(1,D+1):
        if math.gcd(n-d,n)!=1:
            continue
        blockers=sorted((p,a) for a in chosen[1:] for p in primes(math.gcd(n-d,n-a)))
        if not blockers:
            chosen.append(d)
            continue
        for w, rows in zip(wallets,(blockers if len(blockers)==1 else [],blockers[:1],blockers),strict=True):
            for p,a in rows:
                if a>y and p<=a*y*y:
                    w[a].add(p)
    shells={}
    for a in chosen:
        if a<=y:
            continue
        j=a.bit_length()-1
        k=max(1,j.bit_length()-1)
        row=shells.setdefault(j,[k,0,0,0,0,0,0,0,0,0])
        row[1]+=1
        row[2]+=U//a
        row[3]+=-(-U//a)
        for i,w in enumerate(wallets):
            row[4+2*i]+=min(k*U//a,sum(U//p for p in w[a]))
            row[5+2*i]+=min(-(-k*U//a),sum(-(-U//p) for p in w[a]))
    return shells

def certify():
    files=[HERE.parent/"clipped-mass"/"ClippedMass.lean",HERE/"ShellCapture.lean"]
    receipts=set(re.findall(rb"^#print axioms (\S+)",files[1].read_bytes(),re.M))
    check(len(receipts)==3,receipts)
    with TemporaryDirectory() as d:
        for p in files:
            (Path(d)/p.name).write_bytes(p.read_bytes())
            out=subprocess.check_output(["lean","-DwarningAsError=true","-o",p.stem+".olean",p.name],
                                        cwd=d,env={**os.environ,"LEAN_PATH":d})
        got=set()
        for l in out.splitlines():
            m=re.fullmatch(rb"'([^']+)' depends on axioms: \[(.*)\]",l)
            check(m and set(m[2].split(b", "))<={b"propext",b"Quot.sound",b"Classical.choice"},l)
            got.add(m[1])
        check(got==receipts,got)
        subprocess.run(["leanchecker","ShellCapture"],cwd=d,env={**os.environ,"LEAN_PATH":d},check=True)
        print(out.decode(),end="")

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--full",action="store_true")
    ap.add_argument("--lean",action="store_true")
    args=ap.parse_args()
    scan=HERE/"dyadic_hist.cpp"
    tariffs=[int(x) for x in re.search(r"tariff\[\] = \{([^}]+)\}",scan.read_text())[1].split(",")]
    for y,t in zip(LEVELS,tariffs,strict=True):
        tariff(y,t)
    limit=47 if args.full else 23
    with TemporaryDirectory() as d:
        exe=Path(d)/"replay"
        subprocess.run(["g++","-std=c++17","-O3","-Wall","-Wextra","-Werror",scan,"-o",exe],check=True)
        lines=subprocess.check_output([exe,str(limit)],text=True).splitlines()
    data=(HERE/"dyadic.csv").read_text().splitlines()
    def level(row):
        r=row.split(",")
        return int(r[0 if r[0].isdigit() else 1])
    expected=[data[0]]+[l for l in data[1:] if level(l)<=limit]
    check(lines==expected,"census mismatch")
    shells=defaultdict(dict)
    base={}
    for l in lines[1:]:
        r=l.split(",")
        if r[0].isdigit():
            y,D,c,mlo,mhi,*_=map(int,r)
            base[y]=D,c,mlo,mhi
        if r[0]=="shell":
            y,j,*s=map(int,r[1:])
            check(j not in shells[y] and s[4]<=s[6]<=s[8] and s[5]<=s[7]<=s[9] and s[8]<=s[0]*s[3],l)
            shells[y][j]=s
    n=1
    for y in LEVELS:
        if y>limit:
            break
        n*=y
        D,c,l,h=base[y]
        check(D*D<n<=(D+1)**2,("cutoff",y))
        check(tuple(sum(x[i] for x in shells[y].values()) for i in (1,2,3))==(c,l,h),("mass partition",y))
        if y<=23:
            check(independent(n,y,D)==shells[y],("independent exact replay",y))
    # Outward-rounded integer implementation of one-sided square deficit.
    for q,x,w in product(range(1,25),range(35),range(1,9)):
        check(w*q*q<=2*q*w*x+w*max(0,q-x)**2,("variance",q,x,w))
    if args.lean:
        certify()
    print(f"Exact dyadic credit census through Y={limit}; independent GCD to 23 and 6720 weighted deficit controls.")

if __name__=="__main__":
    main()
