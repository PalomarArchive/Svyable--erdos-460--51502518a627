# Prime acquisition deadlines and capacity (REDUCTION)

Target: the full truncated question, not merely the proper-only mean. This is a finite deterministic reduction. No proof of full divergence is claimed.

For a greedy translated set A below n, let t be a positive pure p-power below n. Unless the initial zero consumes p, some m in A is divisible by p and m>=t: otherwise t would pass every earlier coprimality test and be selected. This is a deadline in offset order, not just eventual acquisition. The same argument works for any translate whose only prime factor is p.

If distinct primes p,q have pq>=n, they cannot share an owner m<n: their coprimality implies pq divides m. Thus a family Q of pairwise separated witness primes injects into the selected translates. A witness t_p costs at least 1/(n-t_p) because its owner is at least as large. Summing over the injection proves

    sum_{p in Q} 1/(n-t_p) <= S_b(n).

If all witness primes are nonreserved (including rough ownership and initial zero), all owners are proper. Consequently

    R(n) + sum_{p in Q} 1/(n-t_p) <= S_b(n).

This does not count a rough owner twice. For every n, take Q to be all primes below n with p^2>=n, excluding primes consumed at zero. Then t_p=p gives an explicit unconditional full lower bound, independent of any unknown greedy selections. A necessary condition for a bounded full subsequence is boundedness of this explicit large-prime sum along the same subsequence. There is no asserted uniform divergence of this prime sum: the prime gap issue remains.

For n>=9, take Q={p prime: 2p+2<=n<3p}. The existing interval lemma puts each owner in the proper component, and distinct primes cannot share an owner. This proves the collective bound P_b(n)>=sum_{p in Q}1/(n-p)>=|Q|/n. Unlike a single-prime existence lemma it retains the whole interval count. It still does not prove proper divergence.

The separation hypothesis is essential: p=2 and q=3 can share owner m=6 below n=7, so a capacity-one allocation would double count.

Verification: exact-rational independent Python run passed 800 input/convention cases, 33,914 prime-power acquisition deadlines, and 784 interval bounds. Lean build, six boundary/falsifier cases, and exact transitive axiom audit are automated. Source proofs are candidates until exact-head CI succeeds. No external research or new priority claim.

## Deadline-sensitive improvement

Let t_p be the largest pure p-power below n. A shared owner of p and q must be a multiple of pq at most L=pq floor((n-1)/(pq)), and be at least max(t_p,t_q). Hence max(t_p,t_q)>L excludes shared ownership even if pq<n. For any clique of this separation relation the same injective harmonic budget applies. At n=11, p=2,q=3, deadlines 8,9 exceed L=6; this pays 1/3+1/2=5/6 without counting one owner twice, whereas product separation alone cannot use the pair. At n=13, 12 is an actual shared owner, so the deadline condition is essential. The new inequality is a finite improvement, not a lower bound diverging uniformly with n. Next flip: prove that a suitable deadline-separated clique has divergent harmonic mass on every sequence of bounded full weight, or find an obstruction to this certificate. Exact-head audit now covers 17 declarations. Lean certification pending.
