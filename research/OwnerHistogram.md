# Erdős 460 primorial middle: owner histogram (exact finite computation)

Source definitions: `Svyable/erdos-460` PR #43 `research/Middle.md`
(branch `research/first-escape-window-460`, fetched via `gh api`;
no clone). Finite computation only; no asymptotic claim.

## Definitions and witness assignment (exact)

- `n = P(Y)` product of primes `<= Y`; `D = floor(sqrt(n-1))`.
- Offsets `a = 1..D` scanned increasingly, initial offset `0`; `a`
  selected iff `n-a` coprime to `n` and every earlier selected mark,
  i.e. `gcd(a,n)=1` and no prime `p>Y` divides both `n-a` and an
  earlier selected mark. `M(Y) = sum_{selected, Y<a<=D} 1/a`.
- For each rejected `d` in `(Y,D]` with `gcd(d,n)=1` (anchor
  rejections `gcd(d,n)>1` get no witness), blocking primes are
  `p>Y`, `p | n-d`, with owner `a = owner(p)` = earliest selected
  offset with `p | n-a` (so `a=1` or `Y<a<d`, and `p | d-a`).
  `p` is **qualifying** if `p <= a*Y^2` and
  `d <= p**((log2 log2 p)**4)`. Choose the **smallest qualifying**
  blocking prime, assign it to its owner; distinct primes counted
  once per owner. `H_a = sum 1/p` over distinct primes assigned to
  middle owner `a`; owner-`1` mass reported separately, excluded
  from `sum H_a`. `excess(T) = sum_a max(H_a - T/a, 0)`.
- Second qualifying clause is certified in integers: assigned
  `p>=13` gives `(log2 log2 p)^4 > 12 > 6`, and the checker
  verifies `p^6 >= d` for every chosen witness.
- `T=1` excess is an exact Fraction. `T=sqrt(log Y)` (natural log)
  excess is a float approximation only, labelled `~`.
- All `H_a`, excess, histogram and heavy numbers are
  **assignment-dependent** (smallest qualifying blocker). A
  different witness choice can move mass between owners, change
  multiplicities/delays, and change excess; `M(Y)` and the
  selected set do not depend on the assignment.

## Headline numbers

| Y | D | middle owners | non-anchor rej. | assigned pairs | M(Y) | sum H_a | excess(1) | T=sqrt(log Y) ~ | excess(T) ~ |
|---|---|---|---|---|---|---|---|---|---|
| 13 | 173 | 29 | 5 | 5 | 0.523293710432 | 0.216443154876 | 0.107892143926 | 1.601546 | 0.061445866101 |
| 19 | 3114 | 328 | 198 | 50 | 0.746990356249 | 0.493973658416 | 0.321524843268 | 1.715937 | 0.239943253404 |
| 23 | 14936 | 1289 | 1157 | 168 | 0.870798056628 | 0.642382500829 | 0.422803135824 | 1.770733 | 0.319652832824 |
| 29 | 80434 | 5691 | 7020 | 669 | 0.965678229369 | 0.829927449877 | 0.559131502705 | 1.835019 | 0.434804980801 |
| 31 | 447839 | 26562 | 41890 | 2645 | 1.047796232287 | 0.980384205015 | 0.738802903490 | 1.853102 | 0.604411181248 |

Decimals are exact Fraction values rounded to 12 places; the exact
Fractions (numerator/denominator strings) are in `owner_histogram_data.json`.
Denominator digit counts (M / sum H / excess(1)):

- Y=13: 54 / 7 / 10 digits; owner-1 mass 0.000000000000 (primes []); no-qualifying rejections 0; least blocker not qualifying 0; chosen != least blocker 0.
- Y=19: 824 / 110 / 160 digits; owner-1 mass 0.023944066660 (primes [53, 197]); no-qualifying rejections 0; least blocker not qualifying 0; chosen != least blocker 0.
- Y=23: 3420 / 454 / 538 digits; owner-1 mass 0.034660614813 (primes [37, 131]); no-qualifying rejections 0; least blocker not qualifying 0; chosen != least blocker 0.
- Y=29: 15730 / 2240 / 2789 digits; owner-1 mass 0.012658227848 (primes [79]); no-qualifying rejections 0; least blocker not qualifying 0; chosen != least blocker 0.
- Y=31: 77136 / 10600 / 13553 digits; owner-1 mass 0.000000000000 (primes []); no-qualifying rejections 0; least blocker not qualifying 0; chosen != least blocker 0.

Y=13 exact headline Fractions:

- M(13) = `250918988880946913466084800154401396196038243640481473/479499340195775679371540016042851753825545610326039477`
- sum H_a = `1725337/7971317`
- excess(1) = `210583766/1951798883`
- control: owner 29 assigned primes `[19]`, `H_29 = 1/19`,
  excess(1) contribution `1/19 - 1/29 = 10/551 = 0.018148820327`.

Ratios to log Y (floats):

| Y | sum H / log Y | excess(1) / log Y | excess(T) / log Y ~ |
|---|---|---|---|
| 13 | 0.084385 | 0.042064 | 0.023956 |
| 19 | 0.167765 | 0.109197 | 0.081490 |
| 23 | 0.204874 | 0.134844 | 0.101947 |
| 29 | 0.246467 | 0.166048 | 0.129126 |
| 31 | 0.285494 | 0.215144 | 0.176009 |

## Y = 13 (n = 30030, D = 173)

Multiplicity histogram (m = distinct assigned primes per owner):

| m | owners | sum 1/a | sum H_a |
|---|---|---|---|
| 0 | 24 | 0.398291465640 | 0.000000000000 |
| 1 | 5 | 0.125002244793 | 0.216443154876 |

Delay-ratio histogram over assigned middle pairs (a/p):

| a/p bucket | pairs | mass sum 1/p | share of sum H ~ |
|---|---|---|---|
| [0, 1/2) | 0 | 0.000000000000 | 0.000000 |
| [1/2, 1) | 1 | 0.027027027027 | 0.124869 |
| [1, 2) | 1 | 0.052631578947 | 0.243166 |
| [2, 3) | 2 | 0.077961019490 | 0.360192 |
| [3, 5) | 1 | 0.058823529412 | 0.271774 |
| [5, inf) | 0 | 0.000000000000 | 0.000000 |

Heavy mass (strict a > K p):

| K | pairs | mass | share of sum H ~ |
|---|---|---|---|
| 2 | 3 | 0.136784548902 | 0.631965 |
| 3 | 1 | 0.058823529412 | 0.271774 |
| 5 | 0 | 0.000000000000 | 0.000000 |

Top owners by H_a: a=59 primes=[17] H=0.058823529412 aH~3.4706; a=29 primes=[19] H=0.052631578947 aH~1.5263; a=61 primes=[23] H=0.043478260870 aH~2.6522; a=73 primes=[29] H=0.034482758621 aH~2.5172; a=23 primes=[37] H=0.027027027027 aH~0.6216.
Max delay pair: a=59, p=17, a/p=59/17 ~ 3.470588.

## Y = 19 (n = 9699690, D = 3114)

Multiplicity histogram (m = distinct assigned primes per owner):

| m | owners | sum 1/a | sum H_a |
|---|---|---|---|
| 0 | 285 | 0.544454484936 | 0.000000000000 |
| 1 | 36 | 0.125514452591 | 0.260848984696 |
| 2 | 7 | 0.077021418722 | 0.233124673720 |

Delay-ratio histogram over assigned middle pairs (a/p):

| a/p bucket | pairs | mass sum 1/p | share of sum H ~ |
|---|---|---|---|
| [0, 1/2) | 4 | 0.010816370825 | 0.021897 |
| [1/2, 1) | 9 | 0.088253525791 | 0.178660 |
| [1, 2) | 10 | 0.058370043001 | 0.118164 |
| [2, 3) | 6 | 0.090894010747 | 0.184006 |
| [3, 5) | 6 | 0.105710425982 | 0.214000 |
| [5, inf) | 15 | 0.139929282069 | 0.283273 |

Heavy mass (strict a > K p):

| K | pairs | mass | share of sum H ~ |
|---|---|---|---|
| 2 | 27 | 0.336533718798 | 0.681279 |
| 3 | 21 | 0.245639708051 | 0.497273 |
| 5 | 15 | 0.139929282069 | 0.283273 |

Top owners by H_a: a=61 primes=[23, 83] H=0.055526453641 aH~3.3871; a=31 primes=[29, 59] H=0.051431911163 aH~1.5944; a=131 primes=[31, 139] H=0.039452309120 aH~5.1683; a=167 primes=[67, 71] H=0.029009880177 aH~4.8446; a=137 primes=[43, 191] H=0.028491416048 aH~3.9033.
Max delay pair: a=1117, p=61, a/p=1117/61 ~ 18.311475.

## Y = 23 (n = 223092870, D = 14936)

Multiplicity histogram (m = distinct assigned primes per owner):

| m | owners | sum 1/a | sum H_a |
|---|---|---|---|
| 0 | 1148 | 0.556721016045 | 0.000000000000 |
| 1 | 118 | 0.209109809968 | 0.350644932861 |
| 2 | 19 | 0.099157337590 | 0.265431870414 |
| 3 | 4 | 0.005809893025 | 0.026305697555 |

Delay-ratio histogram over assigned middle pairs (a/p):

| a/p bucket | pairs | mass sum 1/p | share of sum H ~ |
|---|---|---|---|
| [0, 1/2) | 23 | 0.034049755433 | 0.053005 |
| [1/2, 1) | 16 | 0.028604849122 | 0.044529 |
| [1, 2) | 25 | 0.126179044158 | 0.196424 |
| [2, 3) | 17 | 0.068863786276 | 0.107201 |
| [3, 5) | 39 | 0.156575513407 | 0.243742 |
| [5, inf) | 48 | 0.228109552433 | 0.355099 |

Heavy mass (strict a > K p):

| K | pairs | mass | share of sum H ~ |
|---|---|---|---|
| 2 | 104 | 0.453548852116 | 0.706042 |
| 3 | 87 | 0.384685065840 | 0.598841 |
| 5 | 48 | 0.228109552433 | 0.355099 |

Top owners by H_a: a=191 primes=[29] H=0.034482758621 aH~6.5862; a=37 primes=[31, 983] H=0.033275358514 aH~1.2312; a=241 primes=[59, 83] H=0.028997345313 aH~6.9884; a=227 primes=[43, 263] H=0.027058095322 aH~6.1422; a=103 primes=[41, 853] H=0.025562576845 aH~2.6329.
Max delay pair: a=12653, p=521, a/p=12653/521 ~ 24.285988.

## Y = 29 (n = 6469693230, D = 80434)

Multiplicity histogram (m = distinct assigned primes per owner):

| m | owners | sum 1/a | sum H_a |
|---|---|---|---|
| 0 | 5094 | 0.541388416310 | 0.000000000000 |
| 1 | 551 | 0.307735513335 | 0.497313726144 |
| 2 | 23 | 0.076437381709 | 0.200658661950 |
| 3 | 20 | 0.012631393682 | 0.048993340298 |
| 4 | 3 | 0.027485524333 | 0.082961721485 |

Delay-ratio histogram over assigned middle pairs (a/p):

| a/p bucket | pairs | mass sum 1/p | share of sum H ~ |
|---|---|---|---|
| [0, 1/2) | 72 | 0.048121806198 | 0.057983 |
| [1/2, 1) | 67 | 0.085316414605 | 0.102800 |
| [1, 2) | 87 | 0.123153099272 | 0.148390 |
| [2, 3) | 75 | 0.082092930413 | 0.098916 |
| [3, 5) | 105 | 0.122980312703 | 0.148182 |
| [5, inf) | 263 | 0.368262886685 | 0.443729 |

Heavy mass (strict a > K p):

| K | pairs | mass | share of sum H ~ |
|---|---|---|---|
| 2 | 443 | 0.573336129802 | 0.690827 |
| 3 | 368 | 0.491243199388 | 0.591911 |
| 5 | 263 | 0.368262886685 | 0.443729 |

Top owners by H_a: a=397 primes=[47, 107, 373, 3449] H=0.033593294397 aH~13.3365; a=577 primes=[31, 3739] H=0.032525515706 aH~18.7672; a=47 primes=[43, 211, 499, 1429] H=0.030698948525 aH~1.4429; a=103 primes=[37] H=0.027027027027 aH~2.7838; a=199 primes=[41, 2311] H=0.024822957014 aH~4.9398.
Max delay pair: a=45743, p=619, a/p=45743/619 ~ 73.898223.

## Y = 31 (n = 200560490130, D = 447839)

Multiplicity histogram (m = distinct assigned primes per owner):

| m | owners | sum 1/a | sum H_a |
|---|---|---|---|
| 0 | 24147 | 0.599696925285 | 0.000000000000 |
| 1 | 2272 | 0.305528101879 | 0.539668493988 |
| 2 | 58 | 0.096984658040 | 0.262683295230 |
| 3 | 83 | 0.039535646278 | 0.137527543664 |
| 4 | 2 | 0.006050900805 | 0.040504872133 |

Delay-ratio histogram over assigned middle pairs (a/p):

| a/p bucket | pairs | mass sum 1/p | share of sum H ~ |
|---|---|---|---|
| [0, 1/2) | 259 | 0.050977293862 | 0.051997 |
| [1/2, 1) | 166 | 0.046389578655 | 0.047318 |
| [1, 2) | 319 | 0.104307440999 | 0.106394 |
| [2, 3) | 266 | 0.116469696260 | 0.118800 |
| [3, 5) | 435 | 0.184741440109 | 0.188438 |
| [5, inf) | 1200 | 0.477498755129 | 0.487053 |

Heavy mass (strict a > K p):

| K | pairs | mass | share of sum H ~ |
|---|---|---|---|
| 2 | 1901 | 0.778709891499 | 0.794291 |
| 3 | 1635 | 0.662240195239 | 0.675490 |
| 5 | 1200 | 0.477498755129 | 0.487053 |

Top owners by H_a: a=101 primes=[41, 73, 379] H=0.040727396467 aH~4.1135; a=181 primes=[47, 97, 577, 76243] H=0.033332092306 aH~6.0331; a=233 primes=[37] H=0.027027027027 aH~6.2973; a=113 primes=[53, 131] H=0.026501512315 aH~2.9947; a=167 primes=[43] H=0.023255813953 aH~3.8837.
Max delay pair: a=272771, p=3313, a/p=272771/3313 ~ 82.333535.

## Controls and cross-checks

- Positive: n=8 and n=16 select exactly {1,3,5} through offset 5
  (direct gcd greedy). Y=13 owner 29 <- prime 19, H_29=1/19,
  excess(1) contribution 10/551.
- Falsifier: n=10 rejects offset 5 (selects {1,3} through 5);
  n=8 rejects 2; n=16 rejects 4.
- Boundary: qualifying allows p = a*Y^2, rejects p = a*Y^2+1;
  heavy is strict (a = K p excluded); Y=13 D=173 is selected and
  included in M; offset a=Y is not middle; D^2 <= n-1 < (D+1)^2.
- Independent greedy: for Y<=23 hit-scheduling selected set equals
  direct-gcd greedy. For every Y, M, least-blocker middle mass h,
  and owner-1 mass lie inside PR43 `research/middle.csv` 1e-12
  enclosures (exact Fraction comparison), and D / middle count
  match the CSV. Note upstream h is least-blocker mass before size
  restrictions; here the qualifying filter is reported per Y above
  (least-not-qualifying / chosen!=least counts).
- Invariants: offset accounting, assigned sets disjoint across
  owners, witness divisibility p|n-a, p|n-d, p|d-a, p<=d,
  delay-bucket mass sums exactly to sum H_a, heavy masses nested,
  sum H_a <= M + excess(1) exactly.
- No bare check statements; every check is an explicit raise, so
  `python3 -O` runs identical checks.

## Limitations

- Assignment-dependent: smallest qualifying blocker is one
  deterministic choice, not canonical. Excess under this assignment
  neither proves nor refutes the bounded-subsequence target;
  Middle.md's sufficient lemma needs an assignment with
  excess(sqrt(log Y)) = o(log Y) for every large Y. These five
  finite Y values are data, not asymptotics.
- Anchor rejections receive no witness (their cost is the anchor,
  not middle owners); owner-1 mass is excluded from sum H_a.
- Primes never chosen (a smaller qualifying blocker was chosen, or
  the prime's owner is 1) contribute nothing to H_a even if they
  also block rejections.

## Reproduce

    python3 check_excess_histogram.py
    python3 -O check_excess_histogram.py

Regenerates `owner_histogram_data.json` (exact Fractions, selected offsets,
assigned pairs with first choosing rejection) and this file.
