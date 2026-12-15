"""Independent exact integer checks, including strict new-only wheel cases."""
from itertools import product
from math import prod

WHEELS = [(2,), (3,), (5,), (2,3), (2,5), (3,5), (2,3,5), (2,3,7),
          (2,5,7), (3,5,7), (2,3,5,7), (2,3,5,11), (2,3,5,7,11)]

def require(condition, data):
    if not condition:
        raise RuntimeError(data)

tested = old = new = actual = 0
for qs in WHEELS:
    P = prod(qs)
    a = [int(all(i % q for q in qs)) for i in range(P)]
    phi = sum(a)
    C = [0]*P
    old_count = new_count = actual_count = 0
    first_certificate = first_actual = None
    for H in range(1, min(P, max(40, P*30//phi))+1):
        C = [c+a[(j+H-1)%P] for j,c in enumerate(C)]
        S,T = sum(C), sum(c*c for c in C)
        zero_free = min(C)>0
        actual_count += zero_free
        if zero_free and first_actual is None:
            first_actual = H
        old_ok = new_ok = False
        for k in range(1,min((P-1)//2,S//P+3)+1):
            E = T-(2*k+1)*S+P*k*(k+1)
            old_ok |= E < k*(k+1)
            new_ok |= 3*E < k*(k+1)*(2*k+1)
            require(not (new_ok and not zero_free), (qs,H,k,E))
            if 3*E < k*(k+1)*(2*k+1) and first_certificate is None:
                first_certificate = (H,k,S,T,E)
        if qs == (2,3,5) and H == 8:
            require((S,T,old_ok,new_ok)==(64,148,False,True), (S,T,old_ok,new_ok))
        old_count += old_ok
        new_count += new_ok
        tested += 1
    if P == 2310:
        require(first_actual == 14 and first_certificate == (60,12,28800,360792,1152),
                (first_actual,first_certificate))
        require((old_count,new_count)==(0,81), (old_count,new_count))
    print(qs,P,actual_count,old_count,new_count,first_certificate)
    actual += actual_count
    old += old_count
    new += new_count
require((tested,old,new)==(646,356,496), (tested,old,new))
print("wheel windows",tested,"actually zero-free",actual,"old",old,"cone",new)

cases = 0
for P in range(3,8):
    for C in product(range(4), repeat=P):
        if any(abs(C[i]-C[(i+1)%P])>1 for i in range(P)):
            continue
        for k in range(1,(P-1)//2+1):
            E = sum((c-k)*(c-k-1) for c in C)
            require(not (0 in C and 3*E<k*(k+1)*(2*k+1)), (C,k,E))
            cases += 1
require(cases==3640,cases)
for k in range(1,10):
    P=2*k+1
    C=[min(i,P-i) for i in range(P)]
    E=sum((c-k)*(c-k-1) for c in C)
    require(3*E==k*(k+1)*(2*k+1), (k,E))
print("cyclic unit-step tests",cases,"sharp cycles",9)
