# Uniform primorial bias tails

For y≥3, fix an arbitrary residue a modulo P_y, the product of primes ≤y, and put w_y(d)=1_{gcd(d−a,P_y)=1}/V(y). For either cutoff in the variance draft, write v_d=V(t_d)/d. Uniformly in a,y and any lower cutoff D₀≥y, the convergent signed sum Σ_(d>D₀) (w_y(d)−1)v_d is O(1).

For dyadic blocks of left endpoint X between y and y^K, with K a fixed sufficiently large absolute constant, use Li's [crude interval sieve](https://arxiv.org/html/2606.17955v2#S2) with sifting level y. The old-sieved count is O(X/log y), the factor 1/V(y) is O(log y), and absolute weighted mass is O(1/log X) on the block. The block sum over this range is O_K(1).

For X≥y^K, on any prefix of a block of length H≤X use the [beta sieve (4.13)](https://arxiv.org/html/2606.17955v2#S4) with level floor(√X), cutoff y, and arbitrary translation a. Each residue-modulus remainder is ≤1; after dividing by V(y), the count discrepancy from H is at most

    O(H exp(−c log X/log y) + sqrt(X) log y).

The first partial block can be handled by subtracting prefixes. Abel summation with decreasing v_d≪1/(d log d) gives a block contribution bounded by O(exp(−c log X/log y)/log X+log y/(sqrt(X)log X)). Both are summable uniformly in y over dyadic blocks beginning at y^K. This proves the uniform assertion; convergence for fixed y also follows directly from the bounded-discrepancy period.

The proof needs neither a rough-count asymptotic uniform in unbounded Buchstab parameter nor prime powers in the modulus. It is used by the centered oscillation and Haar martingale arguments. Written proof only.
