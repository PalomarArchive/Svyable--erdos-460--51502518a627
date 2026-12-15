# Mandatory owner fibres: a distinct-prime transfer obstruction

Status: finite structural theorem kernel-checked; asymptotic CRT construction
written, conditional only on standard Linnik and prime harmonic estimates.
Not a proof or disproof of Erdős #460. Stacked branch based on acquisition
fixed point 4503806939a8757514849aec71e96fd9eba43bcd (PR #69).
Read-only related burners: earliest-owner 983cb0a, delay-wall f618b07,
reuse-capacity e5b2c0e. They concern repeated harmonic hits, delayed
predecessors or reuse; the present obstruction is distinct mandatory primes.

## Exact theorem (written)

There is an absolute c>0 such that for every sufficiently large prime a,
with Y=a-1, there is an infinite CRT progression of n divisible by P(Y),
whose least omitted prime is a, with the following properties:

* a is actually selected and has no prime factor of n-a <=a.
* There are distinct primes p in (2a,a^2) and distinct prime offsets d
  with a<d<sqrt(n), each anchor-eligible, such that p divides n-a and n-d.
* For every such d the only prime divisor of n-d at most d is its prescribed
  p. Thus every valid witness assignment of all rejected offsets through
  floor(sqrt(n-1)) must use p at d; all these p have the SAME owner a.
* The sum of 1/p over these distinct mandatory labels is >=c. Their
  qualifying uses satisfy p/Y^2 <= a < d <= p^((log_2 log_2 p)^4) for
  sufficiently large a, as required in live #43 Middle.md.

Consequently a*H_a >= c*a, despite the owner's cost being 1/a. For any
T(Y)=o(Y), the excess max(H_a-T(Y)/a,0) is bounded below by c/2 on these
primorial multiples for large a. No uniform per-owner transfer with
sublinear load factor, and no uniform o(1) global excess on such multiples,
can follow merely from actual greedy causality and primorial divisibility.

This does not falsify the o(log Y) aggregate excess sought on exact
primorials in #43: a constant lower bound is o(log Y), and the constructed
n are NOT P(Y). No bounded total W or divergent total W is asserted.

## Proof, with every construction parameter fixed in order

Take a sufficiently large prime a>3. Let A be the least power of 2 >=a^2.
For each prime p in (2a,a^2), solve the three congruences

    d_p = A+1 (mod 2A)
    d_p = 1   (mod a)
    d_p = a   (mod p).

They are coprime reduced residue classes: A+1 is odd, a is prime, and
a<p. By Linnik's theorem there is a prime d_p in this class at most
C(2A a p)^L <= C(4a^5)^L for absolute C,L. Also d_p>=A+1>a^2.
The polynomial upper bound is the only reason to use Linnik rather than
ordinary Dirichlet; it makes the qualifying-use bound automatic. Source:
https://londmathsoc.onlinelibrary.wiley.com/doi/10.1112/blms.12990
(least-prime polynomial bound, not an assertion about greedy processes).

Form a directed graph on the candidate primes p, drawing p -> r if
r!=p divides d_p-a. Since d_p-a>0 and is polynomially bounded in a,
it has at most an absolute K distinct prime factors >2a. Thus outdegree
<=K. Every induced subgraph of its undirected symmetrization has at
most K times its vertex count edges, hence a vertex of degree <=2K.
It is (2K)-degenerate and admits a proper (2K+1)-coloring by deleting
low-degree vertices and coloring in reverse. By Mertens' prime harmonic
theorem the candidate total sum_{2a<p<a^2} 1/p tends to log 2. Choose
a color class R with maximum reciprocal mass. It has mass >=c>0,
and for p,r in R distinct, r does not divide d_p-a.
In particular the d_p for p in R are distinct (otherwise each divides
the same difference via its own prime label). The prime labels and
demands are disjoint because all labels <a^2 and demands >a^2.

Put D=max_{p in R} d_p. Prescribe n modulo every prime r<=D:

    n = a (mod r) if r in R,
    n = 2 (mod a),
    n = nonzero safe residue (mod r) if r is one of the demand primes,
    n = 0 (mod r) otherwise.

For a demand prime r choose its safe residue outside {0,1} and all
d_p mod r, p in R. This is possible: |R|+2< a^2<r for large a,
since all candidate labels are odd and <a^2. All moduli are distinct.
CRT gives an infinite progression, from which take any n>D^2.

Every prime r<a divides n. The prime a does not, so it is the least
omitted prime. For r<a, r cannot divide n-a since a is prime, and
a cannot divide n-a since n=2 mod a. Thus n-a is rough through a.
Any earlier shared prime would divide a-b<=a, impossible. The
kernel theorem rough_forced certifies that a is selected.

Each d_p is prime and n is nonzero mod d_p, so anchor-eligible.
For a prime r<=d_p:
- r in R: r divides n-d_p iff r divides d_p-a, hence iff r=p;
- r=a: n-d_p=2-1=1 mod a;
- r a demand prime: safe residue excludes d_p;
- any other r: n=0 mod r and r != d_p, so r cannot divide d_p.

Therefore p is exactly the sole prime <=d_p dividing n-d_p. Also
p divides n-a by construction. The theorem rough_mandatory gives
tau(p)=a, rejection of d_p, and uniqueness of the causal witness.
Any earlier witness prime must divide the positive offset gap and is
<=d_p. No assumption about other rejections or later owners is used.
All d_p^2<n. Finally p<a^2<=aY^2 for a>=3, and the bound
d_p<=C(4a^5)^L with p>2a implies d_p<=p^((log_2 log_2 p)^4)
for sufficiently large a. This proves the claim, including qualification.

## Smaller comparable-label variant and exact controls

For a more economical finite CRT construction, restrict candidate primes
to (2a,4a) and choose d_p prime congruent to a mod p and to -a mod 3.
Linnik gives d_p polynomial in a; d_p!=a and d_p>a, hence d_p>=a+2p>4a.
Use the same cross-incidence graph. Its independent set contains
Omega(a/log a) primes by the prime number theorem and bounded outdegree.
Reserve nonzero residues modulo a and the demand primes avoiding the
demand residues and 1; the candidate count is <a-2 for large a (or truncate
to a-3). The rest is identical. This yields a*H_a>=Omega(a/log a)
even when all mandatory witness primes are within a fixed factor of a.

The optimized-Python regression materializes CRT n and performs independent
direct gcd scans for a=11,31,101,257, giving 6,12,33,75 distinct mandatory
labels. These are controls for the comparable-label variant, not a numerical
estimate of the constant in the broad-range theorem. Both the Linnik use
and the CRT construction are written, not imported or certified in Lean.

## Certified dependency and remaining obligation

MandatoryOwnerFibre.lean imports the exact acquisition ledger from PR69,
not a parallel abstract greedy predicate. Six theorem audits:
earlier_gap, rough_forced, mandatory_witness, rough_mandatory,
assignment_forced, distinct_mandatory_fibre. All use only propext and
Quot.sound. In particular, every possible assignment is forced to the
specified labels, even if it is chosen adversarially after the scan.

This kills the pointwise transfer route, including a bound on distinct
labels per owner under primorial divisibility. It does NOT kill a global
aggregate inequality. To close the original middle band, concentrate on
the combined exceptional-owner cost restricted to the common endpoint
n=P(Y), or on a genuinely joint arithmetic constraint across owner
fibres. The current construction deliberately uses a large CRT modulus,
so a modulus-only or local-height proof that forgets the least realizing
integer cannot distinguish it from the exact-primorial target.

Replay from research/ (Lean 4.36.0):

    tmp=$(mktemp -d)
    lean -DwarningAsError=true -o "$tmp/AcquisitionFixedPoint.olean" AcquisitionFixedPoint.lean
    LEAN_PATH="$tmp" lean -DwarningAsError=true MandatoryOwnerFibre.lean
    python3 -O mandatory-owner-fibre.py

Both invocations passed locally, as did the independent Python scan.
No fresh independent checkout, Mathlib full Lake build, priority claim,
external submission, contact, or merge. This is a stacked draft only.
