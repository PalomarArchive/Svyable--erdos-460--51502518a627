# Palomar intake card

- Title: Erdős 460(ii): Nondivergence of the proper-only reciprocal sum
- Comparator: `comparator-fc460.json`
- Challenge: `FC460Challenge` (imports Mathlib only; intentional statement holes)
- Solution: `FC460Bridge` (does not import the challenge)
- Main declaration: `FCReference.Erdos460.erdos_460_parts_ii_neg`
- Supporting declarations: `FCReference.Erdos460.properSum_dyadic`, `FCReference.Erdos460.properSum_frequently_le`
- Toolchain: Lean 4.36.0, pinned Mathlib lock; only standard axioms
- Provenance and licensing: project licence `MIT` (`LICENSE`, `formalization.yaml` `project.license`, SPDX headers on the proof modules); copied Formal Conjectures definitions in `FC460Reference.lean`/`FC460Challenge.lean` retain Apache-2.0 (`LICENSES/Apache-2.0.txt`, source licence in `formalization.yaml`). See `README.md`.
- Submit only an immutable head with the required build and Comparator outcomes. Do not use a branch name as the registry revision.
- This is part (ii), not a resolution of the full greedy sum or the rough-only question, and not a claim of historical priority.
