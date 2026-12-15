"""General-anchor, variable-tariff regression with exact Python integers."""
from fractions import Fraction
from math import prod
from collections import Counter
from replay import scan, capacity, require


def run():
    counts=Counter()
    for n in range(2,251):
        fs,tau,selected=scan(n)
        S=set(selected)
        for Y in (1,2,3,5,8,12):
            paid=Fraction(0)
            actual=Fraction(0)
            for L in range(1,n,Y+1):
                U=min(L+Y,n-1)
                rows=[d for d in range(L,U+1) if all(p>Y for p in fs[d])]
                price=lambda d: min(fs[d],default=n+Y+1)
                rows.sort(key=price)
                owners=[a for a in selected if a<L]
                caps=capacity(n,rows,owners)
                C=prod(caps.values())
                rejected=[d for d in rows if d not in S]
                require(prod(price(d) for d in rejected)<=C,("tariff product",n,Y,L))
                t=1
                k=0
                for d in rows:
                    if t*price(d)>C:
                        break
                    t*=price(d)
                    k+=1
                require(len(rejected)<=k,("count",n,Y,L))
                credit=Fraction(len(rows)-k,U)
                actual_here=sum((Fraction(1,d) for d in rows if d in S),Fraction(0))
                require(credit<=actual_here,("mass",n,Y,L))
                paid+=credit
                actual+=actual_here
                counts["windows"]+=1
                counts["rows"]+=len(rows)
                counts["positive_credit"]+=credit>0
                counts["anchor_blocked"]+=sum(any(tau[p]==0 for p in fs[d]) for d in rejected)
                counts["variable_gain"]+=len(rows)-k>max(0,len(rows)-floorlog(C,Y+1))
            require(paid<=actual<=sum((Fraction(1,d) for d in selected if d),Fraction(0)),
                    ("assembly",n,Y))
            counts["assemblies"]+=1
    # Anchor omission is genuinely invalid, even in a singleton priced row.
    fs,tau,S=scan(10)
    require(5 not in S and tau[5]==0 and capacity(10,[5],{})=={},
            "anchor omission falsifier")
    for key,value in sorted(counts.items()):
        print(key,value)


def floorlog(C,b):
    k=0
    while C>=b:
        C//=b
        k+=1
    return k

if __name__=="__main__":
    run()
