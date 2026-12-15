"""Independent exact small-prime replay and rational tariff verification."""
import csv
import math
import re
import subprocess
import sys
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
LEVELS = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]
U = 10**12
S = 10**6

def require(condition, detail):
    if not condition:
        raise ValueError(detail)

def log_bounds(x):
    t = (x - 1) / (x + 1)
    partial = 2 * sum(t**(2*i+1)/(2*i+1) for i in range(32))
    return partial, partial + 2*t**65/(65*(1-t*t))

def check_tariff(y, t):
    k = y.bit_length()-1
    lo, hi = log_bounds(Fraction(y,2**k))
    l2, h2 = log_bounds(Fraction(2))
    require(Fraction(t,S)**2 <= lo+k*l2 <= hi+k*h2 < Fraction(t+1,S)**2, (y,t))

def primes_of(x):
    p = 2
    while p*p <= x:
        if x % p == 0:
            yield p
            while x % p == 0:
                x //= p
        p += 1
    if x > 1:
        yield x

def small(y, n, d, t):
    prior = [0]
    forced, least = {}, {}
    for a in range(1,d+1):
        if math.gcd(a,n) != 1:
            continue
        blockers = sorted((p,b) for b in prior[1:] 
                          for p in primes_of(math.gcd(n-a,n-b)))
        if not blockers:
            prior.append(a)
            continue
        p,b = blockers[0]
        if b>y and p<=b*y*y:
            least[p]=b
            if len(blockers)==1:
                forced[p]=b
    sums={}
    for p,b in least.items():
        L,H=sums.get(b,(0,0))
        sums[b]=(L+(U//p if p in forced else 0), H+(-(-U//p)))
    lo=sum(max(0,l-(-((-(t+1)*S)//b))) for b,(l,h) in sums.items())
    hi=sum(max(0,h-t*S//b) for b,(l,h) in sums.items())
    mass=(sum(U//b for b in prior if b>y),sum(-(-U//b) for b in prior if b>y))
    return len(prior)-2, mass, (len(sums),len(least),len(forced),lo,hi)

def audit_lean():
    expected=set(re.findall(r'^#print axioms (\S+)',(HERE/'MiddleBandExcess.lean').read_text(),re.M))
    permitted={'propext','Classical.choice','Quot.sound'}
    require(len(expected)==7,expected)
    with TemporaryDirectory() as d:
        path=Path(d)
        (path/'MiddleBandExcess.lean').write_bytes((HERE/'MiddleBandExcess.lean').read_bytes())
        out=subprocess.check_output(['lean','-DwarningAsError=true','-o','MiddleBandExcess.olean',
                                     'MiddleBandExcess.lean'],cwd=d,text=True)
        print(out,end='')
        receipts={}
        for line in out.splitlines():
            m=re.fullmatch(r"'([^']+)' (does not depend on any axioms|depends on axioms: \[(.*)\])",line)
            require(m is not None,line)
            receipts[m[1]]=set(filter(None,(m[3] or '').split(', ')))
        require(set(receipts)==expected and all(a<=permitted for a in receipts.values()),receipts)
        import os
        subprocess.run(['leanchecker','MiddleBandExcess'],cwd=d,check=True,
                       env={**os.environ,'LEAN_PATH':d})

def main():
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument('--lean',action='store_true')
    parser.add_argument('--full',action='store_true')
    args=parser.parse_args()
    source=HERE/'owner_hist.cpp'
    tariffs=list(map(int,re.search(r'const U tariff\[\] = \{([^}]+)',source.read_text())[1].split(',')))
    for y,t in zip(LEVELS,tariffs,strict=True):
        check_tariff(y,t)
    with TemporaryDirectory() as d:
        exe=Path(d)/'scan'
        subprocess.run(['g++','-std=c++17','-O3','-Wall','-Wextra','-Werror',str(source),'-o',str(exe)],check=True)
        cap=47 if args.full else 23
        data=subprocess.check_output([str(exe),str(cap)],text=True)
        expected='\n'.join((HERE/'histogram.csv').read_text().splitlines()[:1+2*sum(y<=cap for y in LEVELS)])+'\n'
        require(data==expected,'histogram replay differs')
    rows=list(csv.reader(data.splitlines()))[1:]
    n=1
    for row,x,t in zip(rows[::2],rows[1::2],tariffs[:len(rows)//2],strict=True):
        y,d,count,mlo,mhi,*_=map(int,row)
        n*=y
        require(d*d<n<=(d+1)**2,('strict cutoff',y))
        # For p=3,5,7 no recurring non-anchor hit is possible on these levels.
        # For p=11,13 the respective D is at most 48, and the ceiling is
        # >= p^2 since log_2(log_2(p)) >= log_2(3) > 3/2.
        # For p>=17 the ceiling >=17^16 > D even at Y=47.
        require((d<=5 if y<=5 else d<=48 if y<=11 else d<17**16),y)
        if y<=23:
            r=small(y,n,d,t)
            require((max(0,r[0]),r[1],r[2])==
                    (count,(mlo,mhi),tuple(map(int,x[2:7]))),('independent replay',y,r,row,x))
    if args.lean:
        audit_lean()
    print(f'Exact replay through Y={cap}; independent gcd replay through Y=23.')

if __name__=='__main__':
    main()
