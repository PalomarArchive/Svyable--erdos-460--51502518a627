"""Check exact delay bins, including an independent full-GCD small replay."""
import argparse
import csv
import math
import os
import re
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

U=10**12
S=10**6
HERE=Path(__file__).resolve().parent
LEVELS=(2,3,5,7,11,13,17,19,23,29,31,37,41,43,47)

def expect(test, tag):
    if not test:
        raise ValueError(tag)

def factors(n):
    p=2
    while p*p<=n:
        if n%p==0:
            yield p
            while n%p==0:
                n//=p
        p+=1
    if n>1:
        yield n

def independent(y, n, limit, tariff):
    prior=[0]
    billed={}
    forced=set()
    for d in range(1,limit+1):
        if math.gcd(n-d,n)!=1:
            continue
        blockers=sorted((p,b) for b in prior[1:]
            for p in factors(math.gcd(n-d,n-b)))
        if not blockers:
            prior.append(d)
            continue
        p,a=blockers[0]
        if a>y and p<=a*y*y:
            billed.setdefault(a,set()).add(p)
            if len(blockers)==1:
                forced.add(p)
    result=[0]*9
    checks=0
    for a, ps in billed.items():
        if len(ps)!=1:
            continue
        p=next(iter(ps))
        if a*S<=(tariff+1)*p:
            continue
        # Independently enumerate prior hits in the backward progression.
        earlier=[(j,a-2*p*j) for j in range(1,(a-1)//(2*p)+1)
                 if math.gcd(n-(a-2*p*j),n)==1]
        chosen=[]
        for j,d in earlier:
            qs=sorted(q for b in prior[1:] if b<d
                      for q in factors(math.gcd(n-d,n-b)))
            expect(qs and p not in qs and min(qs)>y, (y,a,p,j,d,qs))
            chosen.append((j,qs[0]))
        for i,(j,q) in enumerate(chosen):
            for k,r in chosen[i+1:]:
                expect(q!=r or (k-j)%q==0,(a,p,j,k,q,r))
                checks+=1
        b=3*min(2,len(earlier))
        result[b]+=1
        if p in forced:
            result[b+1]+=max(0,U//p-(-(-(tariff+1)*S//a)))
        result[b+2]+=max(0,-(-U//p)-tariff*S//a)
    return result,checks

def controls():
    # Full-width two-sided divisibility test on a small box. Equality at a
    # gap of q must be allowed: q=7, s=10, x=1 give j=2 and k=9.
    pairs=0
    for s in range(1,17):
        for q in range(2,24):
            if math.gcd(s,q)!=1:
                continue
            for x in range(q):
                hits=[j for j in range(3*q+1) if (x+s*j)%q==0]
                for i,j in enumerate(hits):
                    for k in hits[i+1:]:
                        expect((k-j)%q==0 and k-j>=q,(s,q,x,j,k))
                        pairs+=1
    expect((1+10*2)%7==(1+10*9)%7==0,'sharp gap')
    return pairs

def row_controls():
    # gcd of the marks equals gcd(first mark, row gap); factor both sides
    # independently. The quotient bound is strict only below L or L².
    count=0
    for n in (30,210,2310,30030):
        for d in range(1,min(n,65)):
            for e in range(d+1,min(n,d+75)):
                G=math.gcd(n-d,n-e)
                expect(G==math.gcd(n-d,e-d),"gcd gap")
                for L in (3,7,11,17):
                    common=[p for p in factors(G) if p>=L]
                    expect(L**len(common)<=e-d,"prime-product gap")
                    expect((e-d)%math.prod(common)==0,"common product")
                    count+=1
    expect(set(factors(math.gcd(1000-142,1000-285))) >= {11,13},"two-prime boundary")
    return count

def lean():
    name="WitnessGap"
    src=(HERE/(name+".lean")).read_bytes()
    ids=set(re.findall(rb"^#print axioms (\S+)",src,re.M))
    expect(len(ids)==6,ids)
    valid={b"propext",b"Classical.choice",b"Quot.sound"}
    with TemporaryDirectory() as d:
        for path, mod in [(HERE.parent/"delay-ownership"/"DelayOwnership.lean","DelayOwnership"),
                          (HERE.parent/"weighted-reuse"/"WeightedReuse.lean","WeightedReuse")]:
            (Path(d)/(mod+".lean")).write_bytes(path.read_bytes())
            subprocess.run(["lean","-DwarningAsError=true","-o",mod+".olean",mod+".lean"],cwd=d,
                           env={**os.environ,"LEAN_PATH":d},check=True)
        (Path(d)/(name+".lean")).write_bytes(src)
        output=subprocess.check_output(["lean","-DwarningAsError=true","-o",name+".olean",name+".lean"],cwd=d,env={**os.environ,"LEAN_PATH":d})
        found=set()
        for line in output.splitlines():
            m=re.fullmatch(rb"'([^']+)' depends on axioms: \[(.*)\]",line)
            expect(m is not None,line)
            found.add(m[1])
            expect(set(m[2].split(b", "))<=valid,line)
        expect(found==ids,(found,ids))
        subprocess.run(["leanchecker",name],cwd=d,env={**os.environ,"LEAN_PATH":d},check=True)
        print(output.decode(),end="")

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--lean",action="store_true")
    ap.add_argument("--full",action="store_true")
    args=ap.parse_args()
    src=HERE/"support_hist.cpp"
    tariffs=list(map(int,re.search(r"const U tariff\[\] = \{([^}]+)",src.read_text())[1].split(",")))
    cap=47 if args.full else 23
    want=1+3*sum(y<=cap for y in LEVELS)
    with TemporaryDirectory() as tmp:
        exe=Path(tmp)/"delay"
        subprocess.run(["g++","-std=c++17","-O3","-Wall","-Wextra","-Werror",str(src),"-o",str(exe)],check=True)
        read=subprocess.check_output([str(exe),str(cap)],text=True).splitlines()
    expect(read==(HERE/"support.csv").read_text().splitlines()[:want],"finite census mismatch")
    rows=list(csv.reader(read[1:]))
    n=1
    check_count=0
    for base,_,delay,t in zip(rows[::3],rows[1::3],rows[2::3],tariffs[:len(rows)//3],strict=True):
        y,limit=map(int,base[:2])
        n*=y
        if y<=23:
            exact,pairs=independent(y,n,limit,t)
            check_count+=pairs
            expect(exact==list(map(int,delay[2:])),(y,exact,delay))
    if args.lean:
        lean()
    print(f"Exact delay replay through Y={cap}; independent GCD split through Y=23 and {check_count} greedy plus {controls()} index-pair checks and {row_controls()} gap-product checks.")
if __name__=="__main__":
    main()

