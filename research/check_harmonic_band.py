"""Exact arithmetic controls for variable-tariff group payment; not a primorial census."""
from fractions import Fraction as Q
from random import Random

def require(condition, label):
    if not condition:
        raise RuntimeError(label)

def pay(credits):
    return sum((Q(c, k) for k, c in enumerate(credits, 1)), Q(0))

def moments(credits):
    mean = Q(sum(credits), len(credits))
    variance = sum(((Q(c)-mean)**2 for c in credits), Q(0))/len(credits)
    return mean, variance

def main():
    rng = Random(460)
    checks = 0
    for m in range(1, 14):
        n = 2**m
        terminal = [0]*(n//2)+[1]*(n//2)
        spread = [k%2 for k in range(1,n+1)]
        require(moments(terminal)==moments(spread)==(Q(1,2),Q(1,4)), "perturbation moments")
        require(pay(terminal)<1, "terminal bounded")
        require(pay(spread)>=Q(m-1,4), "spread grows")
        require(pay([0]*n)==0, "null")
        # Each complete dyadic band has length L, tariffs L..2L-1.
        for r in range(m):
            L=2**r
            block=spread[L-1:2*L-1]
            c=sum(block)
            w=sum((Q(v,k) for k,v in enumerate(block,L)),Q(0))
            require(Q(c,L)<=2*w,"spread band payment")
            checks+=1
    # Positive, boundary, and violated-hypothesis controls.
    require(Q(1)<=2*Q(1,2),"factor-two boundary")
    require(Q(1)>2*Q(1,3),"dropping tariff cap fails")
    for _ in range(1000):
        L=rng.randrange(1,100)
        rows=[(rng.randrange(L,2*L),Q(rng.randrange(0,11),7)) for _ in range(L)]
        mean=sum((c for _,c in rows),Q(0))/L
        weights=sum((c/k for k,c in rows),Q(0))
        require(mean<=2*weights,"random band")
        checks+=1
    print("PASS",checks,"exact band controls; 13 perturbation pairs, null and boundary")
if __name__=="__main__":
    main()
