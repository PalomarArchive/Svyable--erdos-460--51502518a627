module

public import Mathlib.Tactic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Nat.ModEq

@[expose] public section

open Finset

namespace Erdos460.MixedSignBracket

/-!
# Erdős 460, mixed covariance — periodic mean-zero bracket (REDUCTION)

**Status: REDUCTION.** This file does NOT prove Erdős 460, does NOT prove
`R(n) → ∞`, and is not a Palomar submission (no `formal-conjectures` 460
statement exists upstream). `M_D < 0` remains a statement about the
profinite model; see `research/MixedSignBracket.md`.

What is new here: the periodic mean-zero tail bracket of the uniform
small-`p` row bound (`research/MixedSignSmallP.md`, #39) is proved from
scratch in Lean. Previously `bracket_le_of_segments` in
`MixedSignSmallP.lean` only assembled the segmentation as hypotheses
(first segment `≤ w₀`, full blocks `≤ 0`, last segment `≤ 0`); the
segmentation itself was written-only. Here:

1. `bracket_sum_le`: for antitone nonnegative `x`, period `s`, first
   class index `r < s`, and any horizon `J`,
   `s * (class sum) - (total sum) ≤ (s - 1 - r) * x r`.
   This sharpens the note's `B_s ≤ w_{D₀+1}`: the excess is charged
   only to the first class element, with factor `(s-1-r)/s < 1`
   after dividing by `s` (`bracket_le`).
2. `odd_bracket_le`: the bracket in the note's own form — odd
   `d ∈ (D₀, D]`, class `d ≡ T₀ (mod 2s)` where `T₀ = D₀ + 2 + 2r`
   is the first class element, `r < s` — is
   `≤ (1 - 1/s) * w T₀ ≤ w (D₀ + 1)`.
3. `parity_pair_sum_nonpos`: the parity increment over `(D₀, D]`
   (`D₀` odd, `w` antitone nonnegative) is `≤ 0`, in range form.
4. `all_increment_le_of_brackets`: assembly — parity `≤ 0` plus
   brackets `≤ w₀` with nonnegative coefficients gives the all-`d`
   increment bound, now with the bracket bound supplied by (2)
   rather than assumed segment by segment.

Remaining written-only pieces of the uniform row bound: the expansion
identity `2H(p)·corr_d - 2 = 2H(p) ∑_{s>1} c_s (1_{s|d-p} - 1/s)`
and the identification of `{odd d > D₀ : d ≡ p (mod s)}` with a single
class mod `2s` (elementary: `s` odd, `d, p` odd). The numeric inputs
at `D₀ = 1000001` are interval-certified in C (#40/#41), not replayed
in Lean. `E_C ≤ 0` and ML-460 `T(n) → ∞` are unchanged/open.
-/

/-- **Periodic mean-zero bracket, abstract form.** For antitone
nonnegative `x`, period `s`, first class index `r < s`, any horizon
`J`: `s` times the class sum minus the total sum is at most
`(s - 1 - r) * x r`. Proof: peel the first period block; the
compensation `(s-1-r) * x (s+r)` charged by the shifted bracket is
paid by the `s-1-r` entries of the first block after `r`, each
`≥ x (s+r)`. -/
theorem bracket_sum_le {x : ℕ → ℝ} (hx : Antitone x) (hx0 : ∀ j, 0 ≤ x j)
    {s r : ℕ} (hr : r < s) (J : ℕ) :
    (∑ j ∈ Finset.range J, (if j % s = r then (s : ℝ) * x j else 0))
      - ∑ j ∈ Finset.range J, x j
      ≤ ((s : ℝ) - 1 - r) * x r := by
  induction J using Nat.strong_induction_on generalizing x with
  | _ J IH =>
    have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast (by omega : 1 ≤ s)
    have hcoef : (0 : ℝ) ≤ (s : ℝ) - 1 - r := by
      have : r + 1 ≤ s := hr
      have h1 : ((r : ℝ) + 1) ≤ s := by exact_mod_cast this
      linarith
    by_cases hJ : J ≤ s
    · -- Short horizon: at most one class element.
      by_cases hrJ : r < J
      · have hclass : (∑ j ∈ Finset.range J,
            (if j % s = r then (s : ℝ) * x j else 0)) = (s : ℝ) * x r := by
          rw [Finset.sum_eq_single r]
          · simp [Nat.mod_eq_of_lt hr]
          · intro j hj hjr
            rw [Finset.mem_range] at hj
            have hjs : j < s := lt_of_lt_of_le hj hJ
            rw [Nat.mod_eq_of_lt hjs]
            simp [hjr]
          · intro h
            rw [Finset.mem_range] at h
            exact absurd hrJ h
        have htotal : ((r : ℝ) + 1) * x r ≤ ∑ j ∈ Finset.range J, x j := by
          calc ((r : ℝ) + 1) * x r
              = ∑ _j ∈ Finset.range (r + 1), x r := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                push_cast
                ring
            _ ≤ ∑ j ∈ Finset.range (r + 1), x j := by
                apply Finset.sum_le_sum
                intro j hj
                rw [Finset.mem_range] at hj
                exact hx (by omega : j ≤ r)
            _ ≤ ∑ j ∈ Finset.range J, x j := by
                apply Finset.sum_le_sum_of_subset_of_nonneg
                · intro j hj
                  rw [Finset.mem_range] at hj ⊢
                  omega
                · intro j _ _
                  exact hx0 j
        rw [hclass]
        have := htotal
        nlinarith [hx0 r]
      · have hclass : (∑ j ∈ Finset.range J,
            (if j % s = r then (s : ℝ) * x j else 0)) = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          rw [Finset.mem_range] at hj
          have hjs : j < s := lt_of_lt_of_le (lt_of_lt_of_le hj hJ) le_rfl
          have hjr : j ≠ r := by omega
          rw [Nat.mod_eq_of_lt (by omega : j < s)]
          simp [hjr]
        have htotal : 0 ≤ ∑ j ∈ Finset.range J, x j :=
          Finset.sum_nonneg (fun j _ => hx0 j)
        rw [hclass]
        have hxr := hx0 r
        nlinarith [mul_nonneg hcoef hxr]
    · -- Peel the first period block `[0, s)`, shift the rest by `s`.
      have hsJ : s < J := Nat.lt_of_not_le hJ
      have hsplit : ∀ f : ℕ → ℝ,
          ∑ j ∈ Finset.range J, f j
            = (∑ j ∈ Finset.range s, f j)
              + ∑ j ∈ Finset.range (J - s), f (s + j) := by
        intro f
        conv_lhs => rw [show J = s + (J - s) by omega]
        exact Finset.sum_range_add f s (J - s)
      have hclass1 : (∑ j ∈ Finset.range s,
          (if j % s = r then (s : ℝ) * x j else 0)) = (s : ℝ) * x r := by
        rw [Finset.sum_eq_single r]
        · simp [Nat.mod_eq_of_lt hr]
        · intro j hj hjr
          rw [Finset.mem_range] at hj
          rw [Nat.mod_eq_of_lt hj]
          simp [hjr]
        · intro h
          rw [Finset.mem_range] at h
          exact absurd hr h
      have hshift : (∑ j ∈ Finset.range (J - s),
            (if (s + j) % s = r then (s : ℝ) * x (s + j) else 0))
          - ∑ j ∈ Finset.range (J - s), x (s + j)
          ≤ ((s : ℝ) - 1 - r) * x (s + r) := by
        have hmod : ∀ j : ℕ, (s + j) % s = j % s := fun j =>
          Nat.add_mod_left s j
        simp only [hmod]
        exact IH (J - s) (by omega) (fun a b hab => hx (by omega))
          (fun j => hx0 (s + j))
      -- First block lower bound: entries `≤ r` pay `x r` each, the
      -- remaining `s - 1 - r` entries pay `x (s + r)` each.
      have hblock : ((r : ℝ) + 1) * x r
            + ((s : ℝ) - 1 - r) * x (s + r)
          ≤ ∑ j ∈ Finset.range s, x j := by
        have hpoint : ∀ j ∈ Finset.range s,
            (if j ≤ r then x r else x (s + r)) ≤ x j := by
          intro j hj
          rw [Finset.mem_range] at hj
          by_cases hjr : j ≤ r
          · simp only [hjr, ↓reduceIte]; exact hx hjr
          · simp only [hjr, ↓reduceIte]; exact hx (by omega)
        have hsumy : (∑ j ∈ Finset.range s,
              (if j ≤ r then x r else x (s + r)))
            = ((r : ℝ) + 1) * x r + ((s : ℝ) - 1 - r) * x (s + r) := by
          have hsplit2 : (∑ j ∈ Finset.range s,
                (if j ≤ r then x r else x (s + r)))
              = (∑ j ∈ Finset.range (r + 1),
                  (if j ≤ r then x r else x (s + r)))
                + ∑ j ∈ Finset.range (s - (r + 1)),
                  (if r + 1 + j ≤ r then x r else x (s + r)) := by
            nth_rewrite 1 [show s = (r + 1) + (s - (r + 1)) by omega]
            rw [Finset.sum_range_add]
          rw [hsplit2]
          have h1 : (∑ j ∈ Finset.range (r + 1),
              (if j ≤ r then x r else x (s + r)))
              = ((r : ℝ) + 1) * x r := by
            trans (∑ _j ∈ Finset.range (r + 1), x r)
            · apply Finset.sum_congr rfl
              intro j hj
              rw [Finset.mem_range] at hj
              simp [show j ≤ r by omega]
            · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              push_cast
              ring
          have h2 : (∑ j ∈ Finset.range (s - (r + 1)),
              (if r + 1 + j ≤ r then x r else x (s + r)))
              = ((s : ℝ) - 1 - r) * x (s + r) := by
            trans (∑ _j ∈ Finset.range (s - (r + 1)), x (s + r))
            · apply Finset.sum_congr rfl
              intro j _
              simp [show ¬ (r + 1 + j ≤ r) by omega]
            · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              have hcast : ((s - (r + 1) : ℕ) : ℝ) = (s : ℝ) - 1 - r := by
                rw [Nat.cast_sub (by omega : r + 1 ≤ s)]
                push_cast
                ring
              rw [hcast]
          rw [h1, h2]
        rw [← hsumy]
        exact Finset.sum_le_sum hpoint
      rw [hsplit, hsplit, hclass1]
      linarith [hshift, hblock]

/-- Divided form: the mean-zero bracket
`class sum - (1/s) * total sum ≤ ((s-1-r)/s) * x r`. -/
theorem bracket_le {x : ℕ → ℝ} (hx : Antitone x) (hx0 : ∀ j, 0 ≤ x j)
    {s r : ℕ} (hr : r < s) (J : ℕ) :
    (∑ j ∈ Finset.range J, (if j % s = r then x j else 0))
      - (1 / (s : ℝ)) * ∑ j ∈ Finset.range J, x j
      ≤ (((s : ℝ) - 1 - r) / s) * x r := by
  have hs : (0 : ℝ) < s := by exact_mod_cast Nat.lt_of_le_of_lt (Nat.zero_le r) hr
  have h := bracket_sum_le hx hx0 hr J
  have hclass : (∑ j ∈ Finset.range J,
        (if j % s = r then (s : ℝ) * x j else 0))
      = (s : ℝ) * ∑ j ∈ Finset.range J, (if j % s = r then x j else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j % s = r <;> simp [hj]
  rw [hclass] at h
  have hRHS : (((s : ℝ) - 1 - r) / s) * x r = (((s : ℝ) - 1 - r) * x r) / s := by
    ring
  rw [hRHS, le_div_iff₀ hs]
  have heq : ((∑ j ∈ Finset.range J, (if j % s = r then x j else 0))
        - (1 / (s : ℝ)) * ∑ j ∈ Finset.range J, x j) * s
      = (s : ℝ) * ∑ j ∈ Finset.range J, (if j % s = r then x j else 0)
        - ∑ j ∈ Finset.range J, x j := by
    field_simp
  rw [heq]
  exact h

/-- Sharpness control: the factor `s - 1 - r` cannot be improved.
For `x j = 1` on `j ≤ r`, `0` after, at horizon `J = r + 1` the
bracket equals `(s - 1 - r) * x r` exactly. -/
theorem bracket_sum_le_sharp {s r : ℕ} (hr : r < s) :
    (∑ j ∈ Finset.range (r + 1),
        (if j % s = r then (s : ℝ)
          * (if j ≤ r then 1 else 0) else 0))
      - ∑ j ∈ Finset.range (r + 1), (if j ≤ r then (1 : ℝ) else 0)
      = ((s : ℝ) - 1 - r) * (if r ≤ r then (1 : ℝ) else 0) := by
  have hclass : (∑ j ∈ Finset.range (r + 1),
        (if j % s = r then (s : ℝ)
          * (if j ≤ r then 1 else 0) else 0)) = (s : ℝ) := by
    rw [Finset.sum_eq_single r]
    · simp [Nat.mod_eq_of_lt hr]
    · intro j hj hjr
      rw [Finset.mem_range] at hj
      have hjs : j < s := by omega
      simp [Nat.mod_eq_of_lt hjs, hjr]
    · intro h
      rw [Finset.mem_range] at h
      omega
  have htotal : (∑ j ∈ Finset.range (r + 1),
      (if j ≤ r then (1 : ℝ) else 0)) = (r : ℝ) + 1 := by
    trans (∑ _j ∈ Finset.range (r + 1), (1 : ℝ))
    · apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      simp [show j ≤ r by omega]
    · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      push_cast
      ring
  rw [hclass, htotal]
  simp
  ring

/-- Falsifier control: antitonicity is load-bearing. The non-antitone
`x 1 = 10`, `x j = 0` else, at `s = 2`, `r = 1`, `J = 2` violates the bracket
bound (`10 > 0`), so no version of `bracket_sum_le` without the
monotonicity hypothesis can hold. -/
example :
    ¬ ((∑ j ∈ Finset.range 2,
          (if j % 2 = 1 then (2 : ℝ) * (if j = 1 then (10 : ℝ) else 0) else 0))
        - ∑ j ∈ Finset.range 2, (if j = 1 then (10 : ℝ) else 0)
        ≤ ((2 : ℝ) - 1 - 1) * (if 1 = 1 then (10 : ℝ) else 0)) := by
  norm_num [Finset.sum_range_succ]

/-- **Odd bracket in the note's form.** `D₀` odd, `w` antitone
nonnegative, `T₀ = D₀ + 2 + 2r` the first class element (`r < s`):
the class sum over odd `d ∈ (D₀, D]` with `d ≡ T₀ (mod 2s)` minus
`(1/s)` times the odd total is `≤ (1 - 1/s) * w T₀`, hence
`≤ w (D₀ + 1)` — the bound `B_s ≤ w_{D₀+1}` of
`MixedSignSmallP.md`, with the sharper factor. -/
theorem odd_bracket_le {w : ℕ → ℝ} (hw : Antitone w) (hw0 : ∀ j, 0 ≤ w j)
    {D₀ D s r : ℕ} (hD₀ : Odd D₀) (hr : r < s) :
    (∑ d ∈ ((Finset.Icc (D₀ + 1) D).filter Odd).filter
        (fun d => d % (2 * s) = (D₀ + 2 + 2 * r) % (2 * s)), w d)
      - (1 / (s : ℝ))
        * ∑ d ∈ (Finset.Icc (D₀ + 1) D).filter Odd, w d
      ≤ (1 - 1 / (s : ℝ)) * w (D₀ + 2 + 2 * r)
      ∧ (∑ d ∈ ((Finset.Icc (D₀ + 1) D).filter Odd).filter
          (fun d => d % (2 * s) = (D₀ + 2 + 2 * r) % (2 * s)), w d)
        - (1 / (s : ℝ))
          * ∑ d ∈ (Finset.Icc (D₀ + 1) D).filter Odd, w d
        ≤ w (D₀ + 1) := by
  obtain ⟨a, ha⟩ := hD₀
  -- Odd `d ∈ (D₀, D]` are exactly `D₀ + 2 + 2j`, `j < (D - D₀) / 2`.
  set J := (D - D₀) / 2 with hJ
  have htransport : ∀ f : ℕ → ℝ,
      ∑ d ∈ (Finset.Icc (D₀ + 1) D).filter Odd, f d
        = ∑ j ∈ Finset.range J, f (D₀ + 2 + 2 * j) := by
    intro f
    symm
    apply Finset.sum_bij (fun j _ => D₀ + 2 + 2 * j)
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, ⟨a + 1 + j, by omega⟩⟩
    · intro j₁ _ j₂ _ h
      omega
    · intro d hd
      rw [Finset.mem_filter, Finset.mem_Icc] at hd
      obtain ⟨⟨hd1, hd2⟩, b, hb⟩ := hd
      refine ⟨(d - D₀ - 2) / 2, ?_, by omega⟩
      rw [Finset.mem_range]
      omega
    · intro j _
      rfl
  have hclass_iff : ∀ j : ℕ,
      ((D₀ + 2 + 2 * j) % (2 * s) = (D₀ + 2 + 2 * r) % (2 * s))
        ↔ j % s = r := by
    intro j
    have h1 : (D₀ + 2 + 2 * j) % (2 * s) = (D₀ + 2 + 2 * r) % (2 * s)
        ↔ (2 * j) % (2 * s) = (2 * r) % (2 * s) := by
      constructor
      · intro h
        have h' : (D₀ + 2) + 2 * j ≡ (D₀ + 2) + 2 * r [MOD 2 * s] := h
        exact Nat.ModEq.add_left_cancel' (D₀ + 2) h'
      · intro h
        have h' : 2 * j ≡ 2 * r [MOD 2 * s] := h
        exact Nat.ModEq.add_left (D₀ + 2) h'
    rw [h1, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left,
      Nat.mod_eq_of_lt hr]
    constructor
    · intro h; omega
    · intro h; rw [h]
  have hclass_sum :
      (∑ d ∈ ((Finset.Icc (D₀ + 1) D).filter Odd).filter
          (fun d => d % (2 * s) = (D₀ + 2 + 2 * r) % (2 * s)), w d)
        = ∑ j ∈ Finset.range J,
            (if j % s = r then w (D₀ + 2 + 2 * j) else 0) := by
    rw [Finset.sum_filter, htransport]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j % s = r
    · simp [(hclass_iff j).mpr hj, hj]
    · have hP : ¬ ((D₀ + 2 + 2 * j) % (2 * s)
          = (D₀ + 2 + 2 * r) % (2 * s)) :=
        fun h => hj ((hclass_iff j).mp h)
      simp [hP, hj]
  have hodd_sum :
      (∑ d ∈ (Finset.Icc (D₀ + 1) D).filter Odd, w d)
        = ∑ j ∈ Finset.range J, w (D₀ + 2 + 2 * j) := htransport w
  rw [hclass_sum, hodd_sum]
  have hx : Antitone (fun j => w (D₀ + 2 + 2 * j)) :=
    fun j₁ j₂ h => hw (by omega)
  have h := bracket_le hx (fun j => hw0 _) hr J
  have hs : (1 : ℝ) ≤ s := by exact_mod_cast (by omega : 1 ≤ s)
  have hspos : (0 : ℝ) < s := by linarith
  have hfactor : (((s : ℝ) - 1 - r) / s) ≤ 1 - 1 / (s : ℝ) := by
    rw [div_le_iff₀ hspos]
    have hr' : (0 : ℝ) ≤ r := by positivity
    field_simp
    nlinarith [hr']
  have hwT : 0 ≤ w (D₀ + 2 + 2 * r) := hw0 _
  constructor
  · refine le_trans h ?_
    exact mul_le_mul_of_nonneg_right hfactor hwT
  · refine le_trans h ?_
    have h1 : (((s : ℝ) - 1 - r) / s) ≤ 1 := by
      rw [div_le_one hspos]
      have hr' : (0 : ℝ) ≤ r := by positivity
      linarith
    have hcoef : (0 : ℝ) ≤ ((s : ℝ) - 1 - r) / s := by
      apply div_nonneg _ (le_of_lt hspos)
      have : r + 1 ≤ s := hr
      have h1' : ((r : ℝ) + 1) ≤ s := by exact_mod_cast this
      linarith
    calc (((s : ℝ) - 1 - r) / s) * w (D₀ + 2 + 2 * r)
        ≤ 1 * w (D₀ + 2 + 2 * r) :=
          mul_le_mul_of_nonneg_right h1 hwT
      _ = w (D₀ + 2 + 2 * r) := one_mul _
      _ ≤ w (D₀ + 1) := hw (by omega)

/-- **Parity increment.** For antitone nonnegative `x`, the alternating
sum `-x 0 + x 1 - x 2 + ⋯` over any horizon is `≤ 0`. With
`x j = w (D₀ + 1 + j)`, `D₀` odd, this is the parity part of the
all-`d` increment in `MixedSignSmallP.md`. -/
theorem parity_pair_sum_nonpos {x : ℕ → ℝ} (hx : Antitone x)
    (hx0 : ∀ j, 0 ≤ x j) (J : ℕ) :
    ∑ j ∈ Finset.range J, (if Even j then -x j else x j) ≤ 0 := by
  induction J using Nat.strong_induction_on generalizing x with
  | _ J IH =>
    by_cases hJ : 2 ≤ J
    · conv_lhs => rw [show J = 2 + (J - 2) by omega]
      rw [Finset.sum_range_add]
      have hfirst : (∑ j ∈ Finset.range 2,
          (if Even j then -x j else x j)) = -x 0 + x 1 := by
        norm_num [Finset.sum_range_succ]
      have hrest : (∑ j ∈ Finset.range (J - 2),
            (if Even (2 + j) then -x (2 + j) else x (2 + j))) ≤ 0 := by
        have heven : ∀ j : ℕ, Even (2 + j) ↔ Even j := by
          intro j
          constructor
          · rintro ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
          · rintro ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
        simp only [heven]
        exact IH (J - 2) (by omega) (fun a b hab => hx (by omega))
          (fun j => hx0 (2 + j))
      rw [hfirst]
      have h01 : x 1 ≤ x 0 := hx (by norm_num)
      linarith
    · interval_cases J
      · simp
      · norm_num [Finset.sum_range_succ, hx0 0]

/-- **Assembly.** Parity part `≤ 0` and every bracket `≤ w₀` with
nonnegative coefficients give the all-`d` increment `≤ (∑ c) * w₀`.
Unlike `bracket_le_of_segments` in `MixedSignSmallP.lean`, the bracket
bound feeding this is now proved (`odd_bracket_le`), not assumed
segment by segment. -/
theorem all_increment_le_of_brackets {ι : Type*} {S : Finset ι}
    {c B : ι → ℝ} {parity w₀ : ℝ}
    (hparity : parity ≤ 0) (hc : ∀ s ∈ S, 0 ≤ c s)
    (hB : ∀ s ∈ S, B s ≤ w₀) :
    parity + ∑ s ∈ S, c s * B s ≤ (∑ s ∈ S, c s) * w₀ := by
  have h : ∑ s ∈ S, c s * B s ≤ ∑ s ∈ S, c s * w₀ :=
    Finset.sum_le_sum (fun s hs =>
      mul_le_mul_of_nonneg_left (hB s hs) (hc s hs))
  rw [← Finset.sum_mul] at h
  linarith

#print axioms bracket_sum_le
#print axioms bracket_le
#print axioms bracket_sum_le_sharp
#print axioms odd_bracket_le
#print axioms parity_pair_sum_nonpos
#print axioms all_increment_le_of_brackets

end Erdos460.MixedSignBracket
