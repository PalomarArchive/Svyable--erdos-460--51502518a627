# A uniform square-root tail bound

**Status: written unconditional analytic proof.** The elementary factor split and
the distinct-prime charging argument have finite Lean counterparts. The
Brun–Titchmarsh theorem, partial summation, logarithmic estimates, and the
asymptotic wrapper in this note are not claimed to be kernel checked.

## Exact claim

Let `n >= 2`, and let `K` be any subset of `{1, ..., n-1}` such that the positive
integers `n-a`, for `a in K`, are pairwise coprime. Greediness and the anchor are
not needed for this bound. Put

\[
T=n-1,\qquad D=\lfloor\sqrt T\rfloor,\qquad A=D+1,
\]

so that `D^2 <= T < A^2` and `A >= 2`. Define

\[
R_K(n)=\sum_{\substack{a\in K\\a>D}}\frac1a.
\]

Then, uniformly in `n` and `K`,

\[
\boxed{0\le R_K(n)<3.}
\]

Moreover, for `D >= 2`,

\[
R_K(n)
<2\log 2+\frac1{\log(D+1)}
  +\frac2{\log D}+\frac1{D+1}.
\tag{1}
\]

In particular the uniform limit superior is at most `2 log 2`. The claim is
not that this tail tends to zero.

## Arithmetic part: composite rows have distinct small prime labels

If `0 < m < (D+1)^2`, then

\[
m=1\quad\text{or}\quad m\text{ is prime}\quad\text{or}\quad
\exists p\le D:\ p\text{ is prime and }p\mid m.
\tag{2}
\]

For a direct proof, choose a prime divisor `p` of a nonunit `m`. If `p <= D`,
there is nothing left to prove. Otherwise write `m = pk`. Unless `m` is prime,
`k > 1`. The inequalities `p >= D+1` and `m < (D+1)^2` force `k <= D`.
A prime divisor of `k` is then a prime divisor of `m` not exceeding `D`.

The strict inequality in (2) matters: if `D+1` is prime, the number
`m = (D+1)^2` is a counterexample with equality. For every tail offset here,
`a >= A > 0`, so `m = n-a < n <= A^2`; thus (2) applies with the required
strict inequality.

Label each selected composite mark by one such small prime. Two distinct
selected marks cannot have the same label because they are coprime.
Consequently there are at most `pi(D)` selected composite marks, and their
total tail contribution is at most `pi(D)/A`. The unit mark can appear only at
`a = T`, and contributes at most `1/A`. Hence the combined composite and unit
contribution is at most

\[
\frac{\pi(D)+1}{A}\le\frac{D+1}{A}=1.
\tag{3}
\]

All remaining selected marks are prime; we bound them by including every
prime mark in the tail.

## Analytic input: a uniform prime interval bound

Montgomery and Vaughan, *The large sieve*, Mathematika **20** (1973), 119–134,
Theorem 2, printed page 121, equation (1.12), prove

\[
\pi(M+N)-\pi(M)<\frac{2N}{\log N}
\quad(M>0,\ N>1).
\tag{BT}
\]

Primary source: [author-hosted PDF](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf).
DOI: [10.1112/S0025579300004708](https://doi.org/10.1112/S0025579300004708).
The argument below is a deduction from this interval form; no average over
endpoints and no prime number theorem are used.

For real `2 <= t <= T`, set

\[
F_n(t)=\#\{p\text{ prime}:1\le n-p\le t\}.
\]

Every prime counted lies in

\[
(n-t-\tfrac12,\ n-\tfrac12],
\]

an interval of length `t` whose left endpoint is at least `1/2`.
Only containment is needed here; the shift prevents an integral boundary offset
from being lost.
Therefore (BT) implies

\[
F_n(t)<\frac{2t}{\log t}\qquad(2\le t\le T).
\tag{4}
\]

Suppose first that `n >= 4`, so `T >= 3` and `A <= T`. Stieltjes partial
summation, retaining the left limit at the first included offset, gives

\[
\begin{aligned}
\sum_{\substack{p\text{ prime}\\A\le n-p\le T}}\frac1{n-p}
&=\frac{F_n(T)}T-\frac{F_n(A^-)}A
  +\int_A^T\frac{F_n(t)}{t^2}\,dt\\
&<\frac2{\log T}
  +2\log\!\left(\frac{\log T}{\log A}\right).
\end{aligned}
\tag{5}
\]

The subtracted term is nonnegative and was dropped only for an upper bound.
In particular a prime at offset exactly `A` is included, not lost.

The function

\[
g(t)=\frac2{\log t}+2\log\log t
\]

has derivative

\[
g'(t)=\frac{2(\log t-1)}{t(\log t)^2}>0\qquad(t\ge3).
\]

Since `3 <= T < A^2`, the right side of (5) is strictly less than

\[
g(A^2)-2\log\log A=\frac1{\log A}+2\log2.
\tag{6}
\]

Combining (3) and (6) proves

\[
R_K(n)<1+\frac1{\log A}+2\log2\qquad(n\ge4).
\tag{7}
\]

## Uniform constant, including small inputs

If `A >= 6`, (7) is less than `3`. For completely explicit elementary
comparisons, `log 2 > 2/3`, `log 3 > 1`, and `log 2 < 7/10` give

\[
\frac1{\log6}+2\log2<\frac35+\frac75=2.
\]

These logarithm comparisons can be obtained respectively from
`log 2 = 2 integral_0^(1/3) (1-u^2)^(-1) du > 2/3`, the usual series bound
`e < 3`, and the first four exponential-series terms
`1 + 7/10 + (7/10)^2/2 + (7/10)^3/6 > 2`.

If `2 <= A <= 5` and the tail is nonempty, the decreasing-integrand estimate
already gives

\[
R_K(n)\le\sum_{a=A}^{T}\frac1a
<\int_{A-1}^{T}\frac{dt}{t}
\le\log\!\left(\frac{A^2-1}{A-1}\right)
=\log(A+1)\le\log6<2.
\]

An empty tail has weight zero. This handles `n = 2, 3` as well, and proves
the universal strict bound `R_K(n) < 3`.

For (1), use (BT) once more with `M = 1/2`, `N = D`, for `D >= 2`.
Its interval contains exactly the primes at most `D`, so
`pi(D) < 2D/log D`. Retaining `pi(D)/A + 1/A` instead of the coarse bound
`1` in (3), and using (6), proves (1).

## Consequence for the anchored Erdős #460 target

Let `S(n)` be the full selected positive-offset reciprocal sum in the anchored
greedy scan, and let

\[
P(n)=\sum_{\substack{1\le a\le\lfloor\sqrt{n-1}\rfloor\\a\text{ selected}}}\frac1a.
\]

Greedy pairwise coprimality and the theorem give the same-endpoint inequalities

\[
\boxed{P(n)\le S(n)<P(n)+3\quad(n\ge2).}
\tag{8}
\]

Thus `S(n) -> infinity` for all large integers if and only if
`P(n) -> infinity` for all large integers. The forward implication uses the
full-sum threshold `C+3`; the reverse implication uses `P(n) <= S(n)`.
Likewise any actual sequence `n_j -> infinity` with `P(n_j) <= C` has
`S(n_j) < C+3`. A cheap residue vector without such actual endpoints is not
enough.

With the exact finite safe-and-covering mask theorem, define a *cheap shell
lift* to mean an actual integer and prefix mask `(n,B)` satisfying

\[
D^2<n\le(D+1)^2,\qquad W(B)\le C,
\]

with all prime coordinates safe and every missing offset covered by a
strictly earlier selected offset. For `D >= 1`, the shell implies `D < n`;
the finite theorem therefore identifies `B` with the actual greedy prefix.
The unresolved statement is precisely: for every fixed `C`, sufficiently
large `D` have no cheap shell lift. Equivalence with divergence follows from
(8) and the unique square shell containing each endpoint.

If cheap shell lifts instead existed at an unbounded set of `D`, choose
strictly increasing `D_j` among them. Their endpoints are strictly increasing:

\[
n_{j+1}>D_{j+1}^2\ge(D_j+1)^2\ge n_j.
\]

Equation (8) would then give a bounded **full** reciprocal sum on that
sequence. Neither eventual shell exclusion nor an unbounded family of cheap
shell lifts is proved by this note.
