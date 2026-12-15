# Strict anchored Erdős 460 — residue collisions

Status: finite theorems checked; full divergence and bounded full-sum subsequence remain open. No priority or novelty claim.

## Finite core
The exact rule is A(n,a) iff a<n and every selected b<a has gcd(n-a,n-b)=1. The unanchored rule additionally requires a>0. Definitions of S, US, T (rough, a²<n), lower+deep joint, and the primorial restriction are in FirstPrinciples.lean.

A later selected owner b of p forces every earlier p-hit c to be rejected by a selected d<c with a different prime q that does not divide n-b. This is chronological, not just divisibility feasibility.

In the even anchored quarter-rough regime (a≥8, a>3 P⁺(n)), rejected candidates a with a²<n and P⁻(n-a)>a/4 have a positive selected owner b and odd prime p with a=b+2p, 2b<a. Assign one witness to each rejection. Let R be assigned reciprocal mass, W_b its fibre mass. Cauchy–Schwarz gives R²≤S(n) sum_b b W_b². The diagonal is ≤R/2. If p≠q are assigned to the same owner, pq divides n-b and b<min(2p,2q)≤pq; hence b=n mod pq. Their ordered pair contribution is b/((b+2p)(b+2q)). Sum these contributions over all arithmetically eligible ordered pairs to form V(n,L,D), with both targets in [L,D], strict square-root cutoff and quarter-rough. Then R²≤S(n)(R/2+V). The Lean theorem actual_collision_bound proves this for valid selected-owner fibres, not the separate global witness-generation theorem.

## Written analytic direction — not checked in Lean
Far witnesses satisfy b log n≤a log p. Their reciprocal mass is ≤S(n) by product divisibility. The near witnesses satisfy the reverse strict inequality. The same finite proof restricts the collision bill to near pairs (the checked module uses the unrestricted bill). If Q is the total candidate mass, S≤C implies R_near≥Q−2C and V_near≥R_near²/C−R_near/2. A sufficient pointwise flip is to prove, along every cofinal sequence with S≤C, that a chosen valid quarter-rough candidate mass Q tends to infinity and V_near=o(Q²). Neither estimate is established. A bound on one separate sequence or on an average does not suffice. The candidate supply is itself an obstruction; no assertion of a lower linear sieve at cutoff a/4 is made.

## Genuine adversaries
For any fixed residue class r mod M and D large, let Q_D be the product of primes ≤D not dividing M. Choose M<k≤2M with Q_D k≡r mod M, and take n=Q_D k. Every selected a≤D has only prime factors dividing M. The prefix mass is thus ≤product_{p|M}(1−1/p)^(-1). This is a bounded PREFIX, not a bounded full sum.

For any fixed integer r₀≥2 in that same residue class, take n=Q+r₀ where Q is divisible by M and all primes ≤D. For primes r₀<p≤D−r₀, offset r₀+p is forced: any conflict prime divides p and an earlier hit must be r₀, which is rejected by the anchor. Their reciprocal mass diverges with D. This proves large full sums in every fixed residue class and illustrates why a fixed CRT cylinder does not decide the full liminf.

Exhaustive even-endpoint tests with a≥8, a²<n, a³<64n: owner reuse first at n=316, b=1, a=11,15; normalized charge >1 first at n=3008, b=5, a=11,19,27,31. With a>3P⁺(n), reuse first at n=2592, b=7, a=17,29; normalized charge >1 first at n=171828, b=79, a=161,197,221 (witness primes 41,59,71). These are computational minima only. No unbounded bounded-full-sum sequence is established.

## Existing draft comparison
#119/#132 already encode first-hit/peeling; #111/#122 handle quarter-rough and owner wheel; #129 rules out a uniform single-owner charge; #135 addresses far tariff. The present collision transposition is a complementary finite bound on the square of aggregate mass, not a claim to resolve those obstructions. #95/#114 concern upper fringe/profile reductions; #131/#133 do not establish pointwise divergence.

## Audit
Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, warningAsError=true; local compiler exit 0, 24 #print axioms reports, standard axioms only (propext, Classical.choice, Quot.sound), no sorry. Checked source Git blob ec1ffce4659c499d7e07d3c36897f7d3a85a6116. Independent Python exact rational/gcd checks normal and -O agreed; no assertion of PR CI success. No analytic asymptotic was certified.
