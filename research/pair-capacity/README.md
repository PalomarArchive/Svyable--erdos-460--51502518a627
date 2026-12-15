# Two-sided owner-pair capacity

**Status:** unconditional finite bridge under the even anchored saturation convention; not a resolution of Erdős #460. The saturation predicate is imported from the merged PR #73 rather than replaced by a scanner assumption.

For distinct chronological selected offsets `0 < a < t < n`, take nonunit factors `q | n-a`, `p | n-t`. If an anchor-eligible offset `d` between them has both factors, then

* `a + 2q <= d <= t - 2p`;
* any two such hits `d <= e` satisfy `2pq | e-d`;
* for a nonempty increasing list of `r` hits, `2(q+p) + 2pq(r-1) <= t-a`.

The proof uses selected-owner coprimality, the even anchor's parity restriction, divisibility of offset differences, and induction on the list. The inequality is sharp: at `n=106`, actual owners `a=1,t=95` of `q=3,p=11` have hits `7,73`, with `28+66=94`. Thus even genuine greedy selection does not permit charging at most one hit to each ordered factor pair. The Lean control certifies arithmetic; actual greedy ownership is independently checked by a pairwise-gcd scan and a factor-reservation scan. Both scanners agree on all 500 even anchors from 2 through 1000. No minimality beyond the tested range/order is asserted. The computational census is not a theorem over all anchors.

Replay: `bash research/pair-capacity/check.sh` with the repository's pinned Lean toolchain. Five new audited declarations, no sorry, standard axioms only. The imported five declarations are also replayed. See `replay.log` for local results; CI is separate.

**Remaining wall:** pairwise capacity does not bound aggregate reciprocal mass across different future factors sharing the same blocker. The next step is a weighted global allocation across ordered owner pairs, retaining both chronology and the pair-specific spacing. This proof does not import or claim closure of the pending future-prime bridge.
