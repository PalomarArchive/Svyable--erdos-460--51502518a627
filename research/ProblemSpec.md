# Erdős 460: problem before proof

This specification uses the repository's finite truncated formulation. The original infinite-sequence statement and its equivalence to this formulation require a separate source/transport audit; neither is asserted here.

Fix n>=1 and b in {false,true}. In increasing order d=1,...,n-1, accept d iff gcd(n-d,n-e)=1 for every previously accepted positive offset e; when b=true also require gcd(n-d,n)=1. Denote this uniquely determined set by G_b(n). Define S_b(n)=sum_{d in G_b(n)} 1/d. There is no reciprocal at zero.

Full question for each b: for every real C there exists K such that every n>=K has S_b(n)>C. Its exact negation: there exists one real C such that for every K some n>=K has S_b(n)<=C. Do not conflate limsup infinity with convergence to infinity.

Define a positive offset d<n to be rough when n-d has no prime divisor <=d (including n-d=1). Every rough offset is forced: any common prime with an earlier translate divides their positive difference <=d. Let R(n) be the sum over all rough offsets, and P_b(n) the sum over all selected nonrough offsets. Both are nonnegative and S_b(n)=R(n)+P_b(n).

The proper-only question has a negative answer in the previously audited analytic development. It is not the full question. A sufficient positive full certificate is R(n)->infinity. A necessary AND sufficient negative full certificate is a single sequence of arbitrarily late inputs on which both R(n) and P_b(n) are bounded by a common constant. Distinct bounded subsequences cannot be combined. A fixed finite-prefix obstruction also does not bound the full growing sum.

Proof search contract: select the exact proposition before selecting a method. State the initial-zero convention, quantify the growing cutoff, distinguish full/rough/proper, and specify whether the target is pointwise, density, mean, liminf or limsup. No further solution is claimed by this specification. ProblemSpec.lean pins the definitions and logical equivalences; exact-head CI required.
