# Middle owner transfer: mandatory-prime obstruction

Base PR43 72e67ff67ed28a400afadac8103fb898c4b7a89d.
Written finite theorem + local C++ replay, not an asymptotic solution.
Read with PR50, PR51 and PR53. No status transferred from those branches.

Let D=floor(sqrt(n-1)), n=P(Y), and use all accepted offsets Y<a<=D.
For each anchor-eligible rejected d<=D let W(d) be the primes dividing
n-d already owned by a prior selected mark. Let F be the middle-owned
primes appearing as singleton W(d). Every valid assignment contains F.
For each middle owner a let F_a be the sum of 1/p over F at a.
For any assignment sigma and T>=0, F_a<=H_a^sigma, so
E_F(T)=sum_a max(F_a-T/a,0)<=E_sigma(T).
The least-prime assignment L is feasible and F subset L. Therefore
E_F(T)<=min_sigma E_sigma(T)<=E_L(T)<=E_F(T)+sum_{p in L\F}1/p,
by the 1-Lipschitz property of positive part. In particular when the
counts of F and L coincide, L globally minimizes excess for every T,
not just T=sqrt(log Y). This is a written finite argument.

Replay: g++ -O3 -std=c++17 research/owner_hist.cpp -o /tmp/owner_hist
then /tmp/owner_hist 47 > /tmp/owner_hist.csv.
Exact owner counts, joint bins by distinct-prime multiplicity and
ceil(log2(max(1,a/min p))), outward-rounded integer mass units 1e-15.
E diagnostics are floating estimates, not certified bounds.
Every rejected odd anchor-eligible offset is scanned. Any blocker p>Y
has two odd hits at spacing 2p, hence p<=D/2. Scheduling all such hits
is exact. Direct gcd selection cross-check through Y=23. No proper-only
restriction, no sampling. Natural Y between successive primes have
the same primorial and no additional selected offsets in the gap.

Local run completed through 47. Y=13,17,29,31,37,41,43,47 have equal
mandatory and least-assigned distinct middle prime counts. Counts at
Y=19: 49/50; Y=23: 167/168. At 47:
D=784149081, selected=26371097, assigned=mandatory=1801282.
M bounds [1265889592969595,1265889619340692]/1e15.
H bounds [1420586413548392,1420586415349674]/1e15.
Max multiplicity 5, floating max load upper 342.941963589.
For T=sqrt(log 47)<2, summing max(F_bin_lo-2*M_bin_hi,0)
over joint histogram bins gives the exact lower bound
861830318435684/1e15 on every assignment's excess.
Reason: sum positive parts >= positive part of sum in each bin.
Floating diagnostic E ~0.869797615.
Mass lower bound at owners of multiplicity >=2: 0.689938244012259.
Mass lower bound at singleton owners with a/p>4: 0.583957467265976.
The latter is delay alone, not a multi-prime phenomenon.

Controls: Y<=5 empty strict middle; Y=13 direct gcd selection plus
known unique blocker 19 at rejection 67, owner 29; Y=37 forced prime
mass lower 1.105628790481220 exceeds M upper 1.103642034322851.
The exact histogram and fixed-point bounds are computational, not
Lean theorems. The original PR43 exact-head Lean transfer check passed;
this extension has no new kernel certification yet.

Next obligation: bound E_F(sqrt(log Y))=o(log Y) and the optional
least-assignment prime mass, or directly find a different assignment
when optional mass is non-negligible. A lower bound of order log Y on
mandatory excess would refute the positive sufficient lemma but would
NOT prove existence of a bounded middle subsequence. Finite equality
of F and L gives no asymptotic equality. No theorem or falsifier of
the original divergence question claimed.
