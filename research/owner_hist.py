"""Read owner_scan output on stdin. Write owner_hist.csv and owner_excess.csv in cwd."""
import csv
import math
import sys
from collections import Counter, defaultdict
from fractions import Fraction as F
from pathlib import Path

if not __debug__:
    raise SystemExit('Assertions required')
S = 10**22


def atanh_log(x):
    # x in [1,2]. The tail is bounded by the geometric series.
    z = (x-1)/(x+1)
    assert 0 <= z <= F(1,3)
    lower = 2*sum(z**i/i for i in range(1,81,2))
    return lower, lower + 2*z**81/(81*(1-z*z))


def threshold(y):
    k = y.bit_length()-1
    lo, hi = (k*b+r for b,r in zip(atanh_log(F(2)), atanh_log(F(y,2**k))))
    t = math.isqrt(int(lo*S*S))
    assert t*t <= lo*S*S and hi*S*S < (t+1)**2
    return t


def rows(stream, size):
    for _ in range(size):
        yield tuple(map(int,next(stream).split()))


def audit_small(n, pairs):
    # Direct gcd scan and trial division, independent of the event sieve.
    owners = [0]
    least, forced = {}, set()
    for d in range(1,math.isqrt(n-1)+1):
        if math.gcd(n,d) != 1:
            continue
        hits = {}
        for a in owners[1:]:
            g = math.gcd(n-a,n-d)
            for p in range(2,g+1):
                if g%p==0:
                    hits[p]=a
                    while g%p==0:
                        g //= p
                if g==1:
                    break
        if not hits:
            owners.append(d)
        else:
            p=min(hits)
            least[p]=hits[p]
            if len(hits)==1:
                forced.add(p)
    assert pairs==sorted((a,p,int(p in forced)) for p,a in least.items())


def run():
    import itertools
    with Path(__file__).with_name('middle.csv').open() as src:
        ref = {int(row['y']):{k:int(v) for k,v in row.items()} for row in csv.DictReader(src)}
    levels=list(ref)
    out_file=open('owner_hist.csv','w',newline='')
    tot_file=open('owner_excess.csv','w',newline='')
    out=csv.writer(out_file,lineterminator='\n')
    tot=csv.writer(tot_file,lineterminator='\n')
    out.writerow('Y,assignment,primes,delayed,over2T,excess_positive,owners'.split(','))
    tot.writerow('Y,assignment,selected,active,primes,positive,H_low,H_high,E_low,E_high,miss_low,miss_high,singleE_low,singleE_high,noDelayE_low,noDelayE_high'.split(','))
    for level,stop in zip(levels,levels[1:]+[48]):
        header=next(sys.stdin).split()
        y,n,total,size=map(int,header[1:])
        assert header[0]=='Y' and y==level and total==ref[y]['count']
        data=rows(sys.stdin,size)
        if y<=23:
            data=list(data)
            audit_small(n,data)
        ts={v:threshold(v) for v in range(y,stop)}
        hist=defaultdict(Counter)
        sums=defaultdict(lambda: [0]*13)
        h12=[0,0]
        forced_13=False
        for a,fiber in itertools.groupby(data, key=lambda x:x[0]):
            items=list(fiber)
            if a==1:
                continue
            assert y<a and a*a<n
            ps=[p for _,p,_ in items]
            fs=[p for _,p,f in items if f]
            assert ps==sorted(set(ps)) and (n-a)%math.prod(ps)==0
            for p in ps:
                h12[0]+=10**12//p
                h12[1]+=(10**12+p-1)//p
            if y==13 and a==29:
                forced_13=fs==[19]
            for mode,P in [('least',ps),('mandatory',fs)]:
                if not P:
                    continue
                den=math.prod(P)
                num=sum(den//p for p in P)
                delay=sum(a>p for p in P)
                for v,t in ts.items():
                    big=0
                    missing=[]
                    j=(2*t+S-1)//S
                    assert 2*(t+1)<=j*S
                    for p in P:
                        if a*S>2*t*p:
                            assert a*S>2*(t+1)*p
                            big+=1
                            if not any(math.gcd(n//p-i,n)==1 for i in range(j+1)):
                                assert a>j*p
                                missing.append(p)
                    diff=a*S*num-t*den
                    positive=int(diff>0)
                    if positive:
                        assert diff>den
                    key=(v,mode)
                    hist[key][len(P),delay,big,positive]+=1
                    s=sums[key]
                    s[0]+=1
                    s[1]+=len(P)
                    s[2]+=positive
                    s[3]+=S*num//den
                    s[4]+=(S*num+den-1)//den
                    low=max(0,(diff-den)//(a*den))
                    high=max(0,(diff+a*den-1)//(a*den))
                    s[5]+=low
                    s[6]+=high
                    if len(P)==1:
                        s[9]+=low
                        s[10]+=high
                    if not delay:
                        s[11]+=low
                        s[12]+=high
                    for p in missing:
                        s[7]+=S//p
                        s[8]+=(S+p-1)//p
        assert h12==[ref[y]['hLo'],ref[y]['hHi']]
        if y==13:
            assert forced_13
        for v in ts:
            for mode in ('least','mandatory'):
                key=(v,mode)
                s=sums[key]
                assert s[7]<=2*s[6] and s[5]<=s[4]
                hist[key][0,0,0,0]=total-s[0]
                assert sum(hist[key].values())==total and total>=s[0]
                for k,c in sorted(hist[key].items()):
                    if c or not total:
                        out.writerow([*key,*k,c])
                tot.writerow([*key,total,*s])
                if y<=11:
                    assert s[0]==0
                if y<=31:
                    assert s[4]<=ref[y]['mLo']*(S//10**12)
                if y==37:
                    assert s[3]>ref[y]['mHi']*(S//10**12)
    assert not sys.stdin.read().strip()
    out_file.close()
    tot_file.close()


if __name__=='__main__':
    run()
