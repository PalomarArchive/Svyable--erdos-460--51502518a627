# Causal lag and terminal-prime independence

Status: PURE finite free-variant theorem in core Lean 4.36.0.
Not a resolution of strict truncated Erdős #460 divergence.
Base: d61b038d65eb93dcee0a57c981552d3ee35a63e4 (PR #68). Novelty not established.

## Scan and rank

FC issue [#741](https://github.com/google-deepmind/formal-conjectures/issues/741)
is open; the expected main-branch path
FormalConjectures/ErdosProblems/460.lean returned 404. The recent
[Palomar JSON feed](https://data.palomar-registry.org/recent.json)
was searched for erdos-460, Erdős Problem 460 and greedy coprime with
no hits; not a complete archive or private-submission check.
Chojecki, [January 13 2026, sections 1–3 and 5](https://www.ulam.ai/research/erdos-460-v2.pdf)
distinguishes the two conventions and unrestricted divergence from
the strict truncated pointwise question. His mean/limsup claims do
not settle pointwise divergence. The displayed fixed-power-band
calculation on p.4 alone also does not establish the claimed
log-log growth (the sum over that band is bounded); no analytic
claim from that calculation is used here. Eric Li,
[An Average-Order Theorem for a Shifted Pairwise-Coprime Extremal Problem](https://arxiv.org/abs/2606.17955),
was located bibliographically, but the primary text could not be
reopened in this scan, so no exact theorem or priority comparison
with it is asserted.

Rank: sharp causal lag and terminal coordinate separation have high
bridge leverage, bounded effort, and short Lean closure distance.
A full bounded-weight construction has greater value but unresolved
global endpoint height. Polynomial all-shift periods were already
killed; no repeat search. No literature priority claim.

## Exact theorem

Let n be even and own all primes below q (q need not itself be prime
or least omitted). Let B satisfy the strict anchored greedy
recurrence. For anchor-eligible d<n, a positive earlier selected
offset a can conflict with d only if

    a + 2*q <= d.

Reason: a and d are odd. A shared prime divides d-a, is odd, and
is at least q because both marks are coprime to n. It fits at least
twice in the positive even gap.

Consequently B(d) iff gcd(n-d,n)=1 and n-d is coprime to every
selected positive a<d with a+2*q<=d. Lean: collision_lag,
lag_accept_iff. Sharp: n=14, q=3, a=5, d=11; selected a blocks d
by prime 3, with gap exactly 2q.

Now let n,m>D be even, both own all primes below q, and agree
modulo every prime r<=D other than p. Suppose p is odd, 2*p>D,
and D<p+2*q. Then for every 0<d<=D with d!=p,

    B_n(d) iff B_m(d).

The theorem permits any odd p satisfying the bounds; the intended
coordinate p is prime. Strong induction on d: the anchor test can
differ only if p divides d, requiring d=p. Positive selected
owners are odd, hence p cannot divide their even positive gaps
through D. The possibly changed earlier bit p lies outside the
causal past. Coprimality transfers at all other prime factors.
Lean: terminal_prime_independent, terminal_prime_transfer,
transfer_gap. Same greedy definition, no profinite-model assumption.

Written corollary: symmetric difference is contained in {p}, so
the reciprocal prefix weights differ by zero or 1/p in absolute
value. Exact fraction replay, not a separate Lean sum theorem.
No assertion that a perturbation necessarily toggles a bit or
that the changed residue has a small endpoint.

## Boundary and QA

n=20, m=92840, p=11, q=3, D=17. The endpoints agree at every
prime through D except 11. At D=16 the symmetric difference is
{11}; at D=17 it is {11,17}. Equality D=p+2q cannot replace
the strict bound. Actual D=17 lists are kernel evaluated in
terminal_boundary_controls, which has no axioms. Residue agreement
and strict positive control independently checked. lag_boundary_controls
is kernel checked.

Independent normal and optimized Python: 499 even-anchor lag
scans and 18576 perturbation pairs, 6262 toggles and 12314 null
pairs. Positive, boundary, falsifier, perturbation pair and null
tested explicitly. No fitted inference.

## Pyramid -> bridge -> clone -> reflect

Pyramid: exact anchored recurrence, prime factor existence, residue
witness and local coprimality. Bridge: parity and small-prime
ownership -> minimum causal delay -> exact terminal independence,
all kernel checked. Clone only the proof plan into the endpoint
solver, not proof status: simultaneous perturbations, odd anchors,
arbitrary terminal coordinates and low-height CRT realizations
are not covered unless their hypotheses are established.
All-shift no-go remains in force. Reflect: terminal separation
can simplify inverse constraints but cannot bound minimum endpoint
globally.

Next flip: prove simultaneous elimination of terminal prime
coordinates under exact eligibility conditions, then price their
allowed residues against the least CRT representative. Missing
asymptotic obligation: bounded weight AND polynomial-size least
endpoint along unbounded depths. No pointwise resolution, registry
submission, or external submission.

## Reproduction

    lean -DwarningAsError=true research/CausalRecurrence.lean
    python3 research/lag-check.py
    python3 -O research/lag-check.py

Exact local Lean exit 0, 45 named declarations, only standard
axioms. Exact-head CI and registry submission are separate gates;
human performs any Palomar submission.
