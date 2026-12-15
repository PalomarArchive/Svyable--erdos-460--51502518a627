# Exact fourth-threshold owner criterion for Erdős #460

*Status: unconditional finite theorem, Lean-verified locally; NOT a solution to full divergence.*

## Pinned source

Written and compiled against `Svyable/erdos-460` main at `845af1dce4134112504e8f0458cb1a33a0131ea5`. The source definition is the strict anchored offset recurrence `Erdos460SecondWindow.Greedy` in `research/SecondWindow.lean`. This is not yet a proof of transport from `Erdos460.Greedy true` in `Finite.lean`, which remains a separate formalization obligation.

## Certified statement

Let `n` be even. Fix `q>=3` with `SmallCovered n q`: every integer `1<k<q` has `gcd(k,n)>1`. In particular, the least prime not dividing an even `n` gives such a `q`. Let `B` obey the actual anchored positive-offset recurrence. For `1<d<n`, `d<=4q`, and `gcd(n-d,n)=1`, the following are equivalent:

- The greedy scan rejects `d`.
- There exist integers `a,g` with `0<a<d`, `q<=g`, `g | (n-a)`, `d=a+2g`, and either `a=1` or `q<=a<2q` and `gcd(a,n)=1`.

**No selection predicate appears on the right-hand side.** Every allowed owner `a` is forced to have been accepted by the earlier scan. The proof uses the previously certified three-q window to discharge the remaining `B a` obligation.

## Mechanism and sharpness

For two distinct anchor-eligible marks with a common divisor `g>1`, the coprimality of `g` to the even endpoint forces `g` odd, while both eligible offsets are odd. SmallCovered gives `g>=q`. The even difference `d-a` is a positive multiple of `g`. Since `0<d-a<4q<=4g`, the multiplier is exactly two. Thus `d=a+2g` with `g<2q`. When `a>1`, the bounds force `q<=a<2q`. Such an `a` passes the earlier greedy test independently of the rest of the history.

The new kind of owner is necessary: `n=14,q=3,d=11` is eligible but rejected by offset `a=5` with `g=3`; offset 1 does not block it. The cutoff is **sharp**. At `n=16,q=3,d=13=4q+1`, the mark 3 is rejected by owner 1, with gap `12=4*3`. No permitted two-step certificate exists. Both finite statements are Lean theorems.

## Verification

On the connected macOS Lean 4.36.0 environment, the following passed with exit 0, warnings as errors, and no `sorry`, `admit`, `unsafe`, or custom axioms:

```sh
cd research
lean -DwarningAsError=true -o SecondWindow.olean SecondWindow.lean
LEAN_PATH="$PWD" lean -DwarningAsError=true FourQ.lean
python3 fourq_check.py
python3 -O fourq_check.py
```

The four printed axiom inventories contain only `propext`, `Classical.choice`, and `Quot.sound`, or no axioms for the exact finite control. An independent direct-gcd replay tested **24,715** anchor-eligible decisions (including **3,730** genuine rejections) over **5,000** even endpoints, with the sharp boundary controls; both Python modes passed.

CI additionally checks proof-source escapes, the exact axiom inventory, Lean compilation, and both replay modes. Do not cite CI as passing until its exact head run is inspected.

## Unproved implications

This result identifies the first new owner beyond the earlier `3q` theorem and rules out arbitrary independent rejection masks through `4q`. It does **not** bound growing sequences of windows, charge multiple owners in the middle band, prove `S(n)->infinity`, or construct a bounded subsequence. The next bridges are (i) formally importing the actual `Finite.Greedy` translated-set interface and (ii) an aggregate weighted collision bound whose dependence on `n` survives as `q` grows. Neither bridge has been claimed.
