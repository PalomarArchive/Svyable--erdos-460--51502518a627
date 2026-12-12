"""Independent exact anchored-gcd replay for the clean-room prime window.

Checks finite statements, not an all-n divergence or bounded subsequence.
"""
from fractions import Fraction
from math import gcd, prod


def require(ok, why):
    if not ok:
        raise AssertionError(why)


def is_prime(p):
    return p >= 2 and all(p % d != 0 for d in range(2, int(p ** .5) + 1))


def prime_product(Y):
    return prod(p for p in range(2,Y+1) if is_prime(p))


def scan(n, D):
    assert n >= 2 and 0 <= D < n
    selected = [0]
    rejected = {}
    for a in range(1,D+1):
        hits = [(b,gcd(n-a,n-b)) for b in selected
                if gcd(n-a,n-b)>1]
        if hits:
            rejected[a] = hits
        else:
            selected.append(a)
    return selected,rejected


def eligible_exception(n,Y,q):
    return any(is_prime(p) and Y < p and (n-1)%p == 0
               and q == 2*p+1 for p in range(Y+1,q))


def validate_prime_window(n,Y):
    assert 2 <= Y and n>3*Y and n % prime_product(Y)==0
    selected,rejected=scan(n,3*Y)
    for q in range(Y+1,3*Y+1):
        if not is_prime(q): continue
        claim = (n%q != 0 and not eligible_exception(n,Y,q))
        assert (q in selected)==claim, ('classification',n,Y,q,claim,
                                        rejected.get(q))
        if q in rejected and n%q != 0:
            assert any(b==1 for b,_ in rejected[q]), ('not-owner-1',n,Y,q)
            p=(q-1)//2
            assert q==2*p+1 and p>Y and is_prime(p) and (n-1)%p==0
    return selected,rejected


def check_all_small():
    count=0
    for Y in range(2,14):
        P=prime_product(Y)
        for k in range(1,min(200,30000//P)+1):
            n=k*P
            if n<=3*Y:continue
            validate_prime_window(n,Y)
            count+=1
    assert count >= 1500,count
    print('PASS exact prime-window iff on',count,'genuine anchored prefixes')


def arithmetic_first_window(n, Y, b):
    """No Run or greedy status is consulted in this certificate."""
    return (Y < b < 3*Y and b < n and is_prime(b) and n%b != 0
            and not eligible_exception(n,Y,b))


def one_hit_five(n,Y,q):
    return any(is_prime(p) and Y < p and (n-1)%p == 0
               and (q==2*p+1 or q==4*p+1)
               for p in range(Y+1,q))


def late_double_hit(n,Y,q):
    return any(arithmetic_first_window(n,Y,b)
               and is_prime(p) and Y<p and (n-b)%p == 0
               and q==b+2*p
               for b in range(Y+1,min(3*Y,q))
               for p in range(Y+1,(q-b)//2+1))


def validate_five_window(n,Y):
    require(Y>=2 and n>5*Y and n%prime_product(Y)==0, ("domain",n,Y))
    selected,rejected=scan(n,5*Y)
    for q in range(Y+1,5*Y+1):
        if not is_prime(q):
            continue
        c=(n%q != 0 and not one_hit_five(n,Y,q)
           and not late_double_hit(n,Y,q))
        require((q in selected)==c, ('five-arithmetic-iff',n,Y,q,c,rejected.get(q)))
        # Every actual b>=2 rejecting prime q must be first-window
        # prime and at exactly its doubled prime stride.
        if q in rejected and n%q != 0:
            for b,g in rejected[q]:
                if b <= 1:
                    continue
                require(arithmetic_first_window(n,Y,b), ("early-owner",n,Y,q,b,g))
                require(Y<b<3*Y, ("owner-range",n,Y,q,b,g))
                require(any(is_prime(p) and Y<p and (n-b)%p==0
                           and q==b+2*p for p in range(Y+1,q)), (
                               'late-history',n,Y,q,b,g))
    return selected,rejected


def check_five_window_arithmetic():
    checks=0
    for Y in range(2,14):
        P=prime_product(Y)
        for k in range(1,min(200,50000//P)+1):
            n=k*P
            if n<=5*Y:
                continue
            validate_five_window(n,Y)
            checks+=1
    require(checks>=1500, checks)
    # The 3Y classification cannot be extended unchanged:
    # selected owner b=11 claims p=13 at n=2520 and kills q=37.
    n,Y=2520,10
    S,R=validate_five_window(n,Y)
    require(11 in S and 37 not in S and late_double_hit(n,Y,37), "late-owner fixture")
    require(not one_hit_five(n,Y,37), "not owner-one fixture")
    # An owner-1 FOURfold hit that the 3Y certificate omits:
    # n=3*P(11)=6930, n≡1 mod13, q=53=4*13+1 prime.
    n,Y=6930,11
    S,R=validate_five_window(n,Y)
    require(n%13==1 and is_prime(53) and 53==4*13+1, "4p+1 fixture")
    require(53 not in S and one_hit_five(n,Y,53), "4p+1 rejected")
    require(not eligible_exception(n,Y,53), "older 2p+1 rule insufficient")
    # First-window owner status is decided by arithmetic, not an
    # arbitrary assignment; verify all b on real strict histories.
    for n,Y in ((2520,10),(6930,11),(30030,13),(5771315550,20)):
        S,R=validate_five_window(n,Y)
        for b in range(Y+1,3*Y):
            if is_prime(b):
                require((b in S)==arithmetic_first_window(n,Y,b), ("history-free",n,Y,b))
    print('PASS five-window arithmetic iff,',checks,
          'actual endpoints; 2p/4p, late-owner, CRT and boundary fixtures')


def check_five_window_weight_bridge():
    # This checks the kernel theorem's *finite* rational-cost transport:
    # the arithmetic-only window is an actual subsum of strict full S(n).
    # Large n fixtures use only prefix scans; no false tail upper bound.
    for n,Y in ((210,7),(2520,10),(6930,11)):
        S,R=scan(n,n-1)
        certificate=sum((Fraction(1,q) for q in range(Y+1,min(5*Y+1,n))
                         if is_prime(q) and n%q!=0
                         and not one_hit_five(n,Y,q)
                         and not late_double_hit(n,Y,q)),Fraction())
        selected_prime=sum((Fraction(1,q) for q in S if Y<q<=5*Y and is_prime(q)),
                           Fraction())
        full_cost=sum((Fraction(1,a) for a in S if a>0),Fraction())
        require(certificate==selected_prime,
                ('exact-weight-transport',n,Y,certificate,selected_prime))
        require(certificate<=full_cost,
                ('strict-full-cost-lower',n,Y,certificate,full_cost))
        print('PASS exact rational five-window lower bound',n,Y,
              'window',round(float(certificate),9),
              'FULL strict anchored',round(float(full_cost),9))


def check_primorial_prefix_period():
    count=0
    for D in range(1,11):
        P=prime_product(D)
        for n in range(D+1,D+51):
            # n and n+P have exactly the same residue mod every
            # possible prime divisor of any gap |a-b| <= D.
            A,_=scan(n,D)
            B,_=scan(n+P,D)
            assert A==B, ('prefix-period',n,D,P,A,B)
            count+=1
    print('PASS primorial-residue determination of prefixes:',count)


def check_sharpness():
    # All possible Y with P(Y)<=2520 have Y<=12.
    assert prime_product(12)<=2520<prime_product(13)
    examples=[]
    for n in range(2,2521):
        for Y in range(2,13):
            if 4*Y>=n or n%prime_product(Y):continue
            selected,rejected=scan(n,4*Y)
            for q in range(3*Y+1,4*Y+1):
                if not is_prime(q) or n%q==0 or q not in rejected:
                    continue
                if eligible_exception(n,Y,q):continue
                later=[(b,g) for b,g in rejected[q] if b>=2]
                if later:
                    examples.append((n,Y,q,later))
    assert examples and examples[0][0:3]==(2520,10,37),examples[:3]
    n,Y,q,later=examples[0]
    assert (11,13) in later and (n-11)%13==(n-37)%13==0
    selected,rejected=scan(n,40)
    assert selected==[0,1,11,13,17,19,29,31],selected
    assert 37 not in selected and not eligible_exception(n,Y,37)
    # No n<2520 with any admissible Y is a counterexample to
    # extending the classification to 4Y, within this audited range.
    print('PASS sharp 3Y boundary, first in exhaustive n<=2520 scan:',
          (n,Y,q,later[0]))


def check_double_owner():
    Y=20
    P=prime_product(Y)
    k=pow(P,-1,23*29)
    n=P*k
    assert (P,k,n)==(9699690,595,5771315550)
    S,R=validate_prime_window(n,Y)
    assert 47 not in S and 59 not in S
    assert (1,23) in R[47] and (1,29) in R[59]
    # Exact rational weight is for the FIRST 60 offsets only.
    prefix=sum((Fraction(1,a) for a in S if a>0),Fraction())
    assert prefix>1
    print('PASS CRT owner-1 double hit, Y20, n=',n,
          'selected-prefix<=60=',S,
          'truncated-prefix-cost=',round(float(prefix),9))


def check_smallest_positive_owner_counterexample():
    hits=[]
    for n in range(2,8):
        S,R=scan(n,n-1)
        for b in S:
            if b==0:continue
            blocked=[q for q in R if is_prime(q)
                     and any(owner==b for owner,_ in R[q])]
            if len(blocked)>=2:
                hits.append((n,b,blocked))
    assert hits==[(7,1,[3,5])],hits
    print('PASS least unrestricted positive-owner double-prime hit n=7')


def main():
    check_all_small()
    check_primorial_prefix_period()
    check_sharpness()
    check_double_owner()
    check_five_window_arithmetic()
    check_five_window_weight_bridge()
    check_smallest_positive_owner_counterexample()
    print('PASS independent clean-room checks; no asymptotic conclusion')


if __name__=='__main__':
    main()
