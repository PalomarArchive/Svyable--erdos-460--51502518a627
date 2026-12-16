# Erdős #460(ii): the proper-only reciprocal sum does not diverge

Exact negative theorem: `FCReference.Erdos460.erdos_460_parts_ii_neg` in `FC460Bridge.lean`. The finite scan starts at offset zero when anchored and always accepts offset one. It tests positive offsets strictly below n. A term is proper iff a prime p ≤ a divides n−a. The proof also gives dyadic bound 84 and arbitrarily late values at most B for every B > 42, in both scan conventions. It gives no verdict on the full-sum or rough-only questions.

## Reproduce

```sh
lake build FC460Bridge
lake env lean -DwarningAsError=true FC460Reference.lean
lake env lean -DwarningAsError=true FC460Bridge.lean
lake comparator --config comparator-fc460.json
```

The CI workflow (`.github/workflows/fc460-proper.yml`) checks out the exact head, builds `FC460Bridge` on Lean 4.36.0 with the Mathlib commit pinned in `lake-manifest.json`, checks that five named endpoints use only `propext`, `Classical.choice` and `Quot.sound`, then runs Comparator with the nanoda and con-ron kernels. Use the run for the exact commit you submit.

## Sources and licenses

- The earlier elementary mean bound is from [Svyable/erdos-460 #124](https://github.com/Svyable/erdos-460/pull/124), head 1a2ead0ecd4fbc635edfbdf6655a706b94d1ce82. The application to the literal finite scan uses injective reflection a ↦ n−a.
- `FC460Reference.lean` and `FC460Challenge.lean` derive their definitions from the [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/a84bc00d47c5d147f24ff94f59c32c1509ceb188/FormalConjectures/ErdosProblems/460.lean), keeping its Apache-2.0 notice and putting the declarations in a fresh namespace. The challenge imports Mathlib only. Its three statement placeholders are deliberate and are not imported by the solution.
- See the [Erdős Problems discussion](https://www.erdosproblems.com/forum/thread/460) and [Paweł Chojecki's note](https://www.ulam.ai/research/erdos-460-v2.pdf) for background and the rough/proper distinction. No historical priority or author endorsement is claimed.
- Licences: every proof module carries an `SPDX-License-Identifier: MIT` header and is covered by `LICENSE`. `FC460Reference.lean` and `FC460Challenge.lean` keep the Formal Conjectures Apache-2.0 header and add a notice of what was changed; the licence text is in `LICENSES/Apache-2.0.txt`. The project licence identifier is `MIT` (`LICENSE`, `formalization.yaml` `project.license`): it covers the proof modules. The copied Formal Conjectures definitions retain Apache-2.0, recorded as the source licence in `formalization.yaml`. Mathlib keeps its own Apache-2.0 licence.
- The copied definitions are unchanged at current FC main [3bc39c3](https://github.com/google-deepmind/formal-conjectures/blob/3bc39c3ca064f803f3c959ece04039846e6b3b33/FormalConjectures/ErdosProblems/460.lean), where part (ii) is still marked open.
- AI-assisted work under Sven Hardy Benson's direction; see `formalization.yaml`.

## FC handoff (after registry verification)

In `FormalConjectures/ErdosProblems/460.lean`, update only `Erdos460.erdos_460.parts.ii` from an open yes/no question to its proved negative resolution: `¬ Filter.Tendsto (properSum true) Filter.atTop Filter.atTop`. Use the current FC convention for negative answers and add the final Palomar `formal_proof` link. Keep parts (i), (iii) and the unanchored full-sum variant untouched. No invented registry ID.
