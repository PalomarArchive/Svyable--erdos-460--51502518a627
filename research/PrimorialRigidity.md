# Primorial rigidity, convention conjugacy, and the first escape band

## Lean-certified finite core (December 12, 2026)

`research/PrimorialRigidity.lean` imports the actual strict anchored
`AcquisitionFixedPoint.selected`, not a relaxed prime-owner assignment.
Lean 4.36.0 compiles twelve named declarations with warnings fatal;
`#print axioms` reports only `propext`, `Classical.choice`, `Quot.sound`.
The reproducible `bash research/check-primorial-rigidity.sh` regenerates
the parent `.olean` and audits names and transitive axioms; dedicated
exact-source CI is in `.github/workflows/primorial-rigidity.yml`.

Certified mathematical consequences for **every** integer endpoint
`D<n` are:

- All selected positive offsets through `D` are exactly `{1}` iff every
  prime `p<=D` divides `n` (`exact_positive_prefix_iff`, `D>=1`).
- With `Q(D)=product_{p<=D} p`, this is equivalent to `Q(D)|n`;
  consequently the endpoint satisfies `Q(D)<=n`.
- If `p<n` is prime, `p\nmid n`, and every smaller prime divides `n`,
  then `p` is selected and no offset `2<=a<p` is selected
  (`first_escape`).

The strong induction crucially uses **actual greedy chronology**:
when `p` is the first missing prime, all earlier selected offsets
are either 0 or 1, and neither can block `p`. This is an exact
prefix-height obstruction to compactness or fixed-window arguments.
It does **not** prove any lower bound for the escaping reciprocal tail,
the full first-escape **band**, or pointwise divergence of the full sum.
The prior written results below are unchanged outside the certified
three conclusions. No originality claim or external registration is made.

2026-12-07. Elementary written proof candidates following ReflectionDescent.md. These are partial results, not a resolution of full truncated divergence. No RH/GRH assumption. No novelty or Lean certification claimed.

Let G_1(n) record positive selected offsets with initial zero included, and G_0(n) those without. Write W_i(n) for the full truncated reciprocal sum and P_i(n) for the proper-only sum. Write Q(D)=product of primes <=D. The offset 1 is always selected for n>=2.

## Exact primorial rigidity

For 2<=D<n,
    G_1(n) intersect [1,D] = {1} iff Q(D) divides n.
Sufficiency: every a>=2 through D shares a prime factor with n. Necessity: induct on primes p<=D. Rejection of p must arise from seed 0 or selected offset 1. In the former case gcd(n-p,n)=gcd(p,n)>1 implies p|n. In the latter case a common prime q divides p-1 and n-1. But q<p, hence q|n by induction, impossible. This includes p=2, where p-1=1. Distinct primes are coprime, so their product divides n.

In particular for n>=3, the first selected offset after 1 is the least prime p not dividing n: such p<n exists by taking a prime factor of n-1. For 2<=D<n the minimum prefix weight 1 has exact periodic density 1/Q(D), rather than just a progression lower bound.

If W_1(n)<=1+eps and 2<=D<min(n,1/eps), then Q(D)|n. Hence among n<=N and n>D there are at most floor(N/Q(D)) such inputs. PNT in the form log Q(D)~D yields an upper natural density bound exp(-(1+o(1))/eps) as eps decreases to zero (take D=ceil(1/eps)-1). For n>=3, W_1(n)>=1+1/p, with p the least missing prime. PNT also gives p<=(1+o(1))log n when p grows, since log Q(p-1)<=log n. Thus W_1(n)>=1+(1-o(1))/log n as n grows. This last bound does not diverge.

## Exact convention conjugacy

For n>=2,
    G_0(n+1) = {1} union {a+1 : a in G_1(n)}.
The first translate of G_0(n+1) is n, after which both scans traverse n-1,...,1 with identical previously selected translates. Induction proves equality. Thus
    W_0(n+1)-W_1(n) = 1-sum_{a in G_1(n)} 1/(a(a+1)).
Since 1 belongs to G_1(n) and the sum telescopes over the full range, the difference belongs to [1/n,1/2]. Full divergence is equivalent in both conventions, as is boundedness along a subsequence (with adjacent inputs). The analogous rigidity statement for G_0(m) is G_0(m) intersect [1,D]={1,2} iff Q(D-1)|(m-1), for 2<=D<m; the case D=2 uses the empty prime product.

## First escape band

Let p>=3 be the least prime not dividing n. For 2<=a<min(n,2p), the offset a is selected iff it is prime q>=p with q not dividing n.

Proof: all composite a<2p have a prime factor <p (indeed a composite with all prime factors >=p is >=p^2), so they are seed-blocked. Primes <p and primes dividing n are seed-blocked. For a remaining prime q in [p,2p), the seed does not block it. An earlier selected positive offset b is either 1 or a prime r in [p,q). A common prime factor of n-q and n-b divides q-b. Both q and b are odd, so q-b is even and <2p. Every prime factor of q-b is <p (2<p and any odd factor <=(q-b)/2<p). Such a prime divides n but cannot divide n-q since q is prime >=p. Thus q is admissible. This characterizes an entire band beyond the first escape, including its exact weight.

More generally, if Q(y)|n for integer y>=2, every selected positive offset other than 1 is y-rough as an offset itself. This follows immediately from seed coprimality, and applies at all cutoffs, not only the first band.

## Proper-weight boundary law

Define ell(m) to be the least prime factor of m>1, and infinity for m=1. The same selected translate m=n-a in the conjugate scan changes from proper when ell(m)<=a to proper when ell(m)<=a+1. The new first offset is rough. Therefore the exact identity is
    P_0(n+1)-P_1(n)
      = sum_{a in G_1(n), ell(n-a)=a+1} 1/(a+1)
        - sum_{a in G_1(n), ell(n-a)<=a} 1/(a(a+1)).
The loss is <=1/2, because a=1 is never proper. In particular P_0(n+1)>=P_1(n)-1/2. Unlike the full sums, the difference has no uniform upper bound. To prove this let M=(Y+2)! and n=M-1. For each prime p<=Y, m=M-p has least prime factor p: p divides m, while each smaller prime q divides M but not p. The offset a=p-1 is therefore forced rough in the seeded scan at n (any conflicting earlier translate would give a prime <=a). It lies exactly on the boundary and contributes 1/p to the gain. Consequently
    P_0(M)-P_1(M-1) >= sum_{p<=Y}1/p - 1/2 -> infinity.
The convention shift removes the duplication in the full problem but does not identify the proper components up to a bounded error.

## Reproducible finite checks

A direct Python gcd scan checked n=2,...,500: 499 exact conjugacy and proper boundary identities, 124251 prefix rigidity equivalences (all 2<=D<n), and the first escape band whenever p>=3. The computation is a sanity check, not proof; the proofs above are independent. See reflection_rigidity_check.py.

## Scope / next gate

The exact-prefix characterization addresses a narrower obstruction than arbitrary bounded full weight. To close the full question one must control all escaping mass at cutoffs growing with n; the first escape weight can tend to zero. The earlier mean-order, forced-rough, and reflection-descent results do not provide that control. Formalize the exact conjugacy and prime-induction lemmas in Lean and perform prior-art review before claiming novelty. Related statements and discussion: https://www.erdosproblems.com/forum/thread/460 and https://www.ulam.ai/research/erdos-460-v2.pdf (unrestricted divergence versus truncated lower bounds).


## Backward shadow rigidity and sparse-prefix certificates (December 12)

**Lean-certified, unconditional finite extension.** For a strict anchored
greedy prefix through D, define the geometric candidate relation
`ShadowCandidate n D a q b` by:
q prime, b<a, b selected, q divides a-b, and b is the unique
selected c<=D with q dividing |a-c|. The endpoint residue is not
assumed in that definition.

The exact equivalence `rejection_iff_shadow` states that for a<n and a<=D,
a is rejected iff a geometric candidate (q,b) has q dividing n-a.
The forward direction uses genuine pairwise coprimality of all selected
marks, including those later than a. If two selected marks have offsets
congruent to a mod q, that residue cannot be realized by n. The reverse
direction requires b<a and therefore preserves actual chronological
ownership. No later selection is claimed to be a blocker itself.

`singleton_shadow_residue` gives both q | n-a and q | n-b and selection
of b when the residual candidate set is a singleton after excluding
known anchor primes from positive owners. `shadow_infers_anchor` uses
a rejected offset with just one prime factor and a certificate eliminating
all positive candidates: that prime must divide n.

`AnchorTrace` composes these deductions on one actual prefix, starting
with no known factors of n. `trace_sound`, `trace_modulus` and
`trace_height` certify that every inferred label is prime and divides n;
for a duplicate-free trace L, prod(L) divides n and prod(L)<=n (n>0).
This is a lower bound on the endpoint height for **arbitrary actual
sparse prefixes**, not just a wholly suppressed prefix.

### Exact witness and falsifier

For every n>13, if offsets 2 and 7 are rejected and 13 is selected,
then 14 divides n (`sparse_prefix_fourteen_dvd`). In the actual n=14
history, (q,b)=(3,1) survives the geometric candidate test for rejected
offset 7 at cutoff 7, but is ruled out at cutoff 13. This is kernel
certified by `n14_late_shadow_control`; the full inferred trace [7,2]
is certified by `n14_trace_control`. Without the later selection
hypothesis the inference is false at n=16: both 2 and 7 are rejected,
13 is rejected and 14 does not divide n
(`n16_missing_shadow_falsifier`).

### Verification

The clean audit recompiles the parent and the full extension with
Lean 4.36.0, warning-as-error, and checks 28 named transitive axiom
reports (12 existing + 16 new) against the standard-only whitelist.
No admissions or custom axioms. Both ordinary and optimized Python
independently replay gcd and factor-owner histories, compare exact
blocker sets, and verify the earlier-only versus later-shadow closures.
Observed: 2,224 actual prefixes, 86,336 rejected rows, 143,078 actual
blocker incidences, 12,989 singleton geometric candidate rows,
103 additional inferred primes in 98 strictly improved prefixes.
These counts are finite regression evidence, not asymptotic estimates.

Reproduce: `bash research/check-primorial-rigidity.sh`.

### Exact wall

A bounded reciprocal sum does not yet force a large enough inferred
anchor modulus. To resolve the original divergence problem, one needs
a same-endpoint bound that, on every hypothesized bounded-full-cost
sequence, either forces an inferred product exceeding n or proves
unbounded escaping reciprocal mass. The new trace gives a certified
way to turn such an arithmetic statement into a contradiction; it
does not prove that asymptotic premise. Neither a bounded-full-cost
sequence nor divergence is established. No historical priority claim.
