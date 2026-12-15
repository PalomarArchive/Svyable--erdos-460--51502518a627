/- Erdős 460 primorial windows, Mira 1201 assembly clone (Dec 11).
   Windows live INSIDE one exact primorial n = P(Y): dyadic shells
   (A, 2A] in the middle band Y < a < sqrt n.  No averaging over
   endpoints, so primorials cannot hide in an exceptional set.
   Three jobs, kept separate as in Ws54Assembly:
     (S) short/bad shell: normalized capped charge x_j <= mu/2
         (the analogue of short-window average zero);
     (L) long window: mean of x_j over shells >= mu > 0
         (OPEN analytic input, equivalent in strength to capped share);
     (V) variance: sum_j (x_j - mu)^2 <= V caps the bad-shell count.
   This file certifies only the finite assembly (V) + (L) => many good
   shells, and that boundedness + (L) alone already forces a positive
   good fraction -- so in the shell clone the variance job is NOT the
   gate; the long-window mean is.  Core-only Lean 4.36.0, no imports. -/

namespace MiraWindows

/-- Bad shells: normalized charge at most half the long-window mean. -/
def bad (xs : List Rat) (mu : Rat) : List Rat :=
  xs.filter fun x => x <= mu / 2

/-- Good shells. -/
def good (xs : List Rat) (mu : Rat) : List Rat :=
  xs.filter fun x => mu / 2 < x

/-- Total squared deviation from the long-window mean (variance job). -/
def varSum (xs : List Rat) (mu : Rat) : Rat :=
  (xs.map fun x => (x - mu) * (x - mu)).sum

theorem bad_sq_ge {x mu : Rat} (hmu : 0 < mu) (hx : x <= mu / 2) :
    (mu / 2) * (mu / 2) <= (x - mu) * (x - mu) := by
  have h1 : 0 <= mu / 2 - x := by grind
  have h2 : 0 <= 3 * mu / 2 - x := by grind
  have h3 : 0 <= (mu / 2 - x) * (3 * mu / 2 - x) := Rat.mul_nonneg h1 h2
  grind

/-- Sum over a filtered sublist is at most the full sum, terms nonneg. -/
theorem sum_filter_map_le {xs : List Rat} {p : Rat -> Bool} {f : Rat -> Rat}
    (hf : ∀ x, 0 <= f x) :
    ((xs.filter p).map f).sum <= (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases hp : p x = true <;> simp [hp] <;> grind [hf x]

/-- A list whose terms are all >= c has sum >= length * c. -/
theorem length_mul_le_sum {ys : List Rat} {f : Rat -> Rat} {c : Rat}
    (hf : ∀ y, y ∈ ys -> c <= f y) :
    (ys.length : Rat) * c <= (ys.map f).sum := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    have hy := hf y (by simp)
    have hrest := ih (fun z hz => hf z (by simp [hz]))
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    push_cast
    grind

/-- (V) Variance caps bad shells: each bad shell pays (mu/2)^2. -/
theorem bad_count_mul_le_varSum {xs : List Rat} {mu : Rat} (hmu : 0 < mu) :
    ((bad xs mu).length : Rat) * ((mu / 2) * (mu / 2)) <= varSum xs mu := by
  have h1 : ((bad xs mu).length : Rat) * ((mu / 2) * (mu / 2)) <=
      ((bad xs mu).map fun x => (x - mu) * (x - mu)).sum := by
    apply length_mul_le_sum
    intro y hy
    have hy' : y <= mu / 2 := by
      have hmem := List.mem_filter.mp hy
      exact of_decide_eq_true hmem.2
    exact bad_sq_ge hmu hy'
  have h2 : ((bad xs mu).map fun x => (x - mu) * (x - mu)).sum <= varSum xs mu := by
    unfold bad varSum
    apply sum_filter_map_le
    intro x
    have hsq : 0 <= (x - mu) * (x - mu) := by
      by_cases hx : 0 <= x - mu
      · exact Rat.mul_nonneg hx hx
      · have hx' : 0 <= mu - x := by grind
        have := Rat.mul_nonneg hx' hx'
        grind
    exact hsq
  grind

/-- Good + bad = all shells. -/
theorem good_add_bad_length (xs : List Rat) (mu : Rat) :
    (good xs mu).length + (bad xs mu).length = xs.length := by
  induction xs with
  | nil => simp [good, bad]
  | cons x xs ih =>
    by_cases h : x <= mu / 2
    · have hgood : ¬ (mu / 2 < x) := by grind
      simp [good, bad, h, hgood] at ih ⊢; omega
    · have hgood : mu / 2 < x := by grind
      simp [good, bad, h, hgood] at ih ⊢; omega

/-- Sum split bound: good shells pay at most C each, bad at most mu/2. -/
theorem sum_le_good_mul_add_bad {xs : List Rat} {mu C : Rat}
    (hC : ∀ x, x ∈ xs -> x <= C) :
    xs.sum <= (good xs mu).length * C + (bad xs mu).length * (mu / 2) := by
  induction xs with
  | nil => simp [good, bad]; grind
  | cons x xs ih =>
    have hxC := hC x (by simp)
    have hrest := ih (fun z hz => hC z (by simp [hz]))
    by_cases h : x <= mu / 2
    · have hgood : ¬ (mu / 2 < x) := by grind
      simp only [good, bad, List.filter_cons, h, hgood, decide_true, decide_false,
        Bool.false_eq_true, ite_false, ite_true, List.length_cons, List.sum_cons] at hrest ⊢
      push_cast
      grind
    · have hgood : mu / 2 < x := by grind
      simp only [good, bad, List.filter_cons, h, hgood, decide_true, decide_false,
        Bool.false_eq_true, ite_false, ite_true, List.length_cons, List.sum_cons] at hrest ⊢
      push_cast
      grind

/-- (L) + boundedness alone force a positive good fraction:
    2 * C * #good >= J * mu.  Variance is redundant in the shell clone
    because the shell upper bound caps every normalized charge. -/
theorem good_fraction_of_mean {xs : List Rat} {mu C : Rat}
    (hmu : 0 < mu) (_hCpos : 0 < C)
    (hC : ∀ x, x ∈ xs -> x <= C)
    (hmean : (xs.length : Rat) * mu <= xs.sum) :
    (xs.length : Rat) * mu <= 2 * C * (good xs mu).length := by
  have hsplit := sum_le_good_mul_add_bad (mu := mu) hC
  have hlen := good_add_bad_length xs mu
  have hbad_le : ((bad xs mu).length : Rat) <= xs.length := by
    have : (bad xs mu).length <= xs.length := by omega
    exact_mod_cast this
  have hbad_term : (bad xs mu).length * (mu / 2) <= (xs.length : Rat) * (mu / 2) :=
    Rat.mul_le_mul_of_nonneg_right hbad_le (by grind)
  push_cast at *
  grind

/-- Pairwise capped <= T * weight, shell by shell (core-only Forall2). -/
inductive PairLE (T : Rat) : List Rat -> List Rat -> Prop where
  | nil : PairLE T [] []
  | cons {c w : Rat} {cs ws : List Rat} :
      c <= T * w -> PairLE T cs ws -> PairLE T (c :: cs) (w :: ws)

/-- Shell assembly: capped charge per shell <= T * selected weight per
    shell, so total capped <= T * M(Y).  Long-window share (L) then
    forces M(Y) large; no endpoint averaging anywhere. -/
theorem sum_capped_le {cs ws : List Rat} {T : Rat}
    (h : PairLE T cs ws) :
    cs.sum <= T * ws.sum := by
  induction h with
  | nil => simp
  | cons h _ ih => simp only [List.sum_cons]; grind

theorem share_forces_middle {cs ws : List Rat} {T cL : Rat}
    (h : PairLE T cs ws)
    (hshare : cL <= cs.sum) :
    cL <= T * ws.sum := by
  have := sum_capped_le h; grind

/-- Controls.  Positive: constant charge, no bad shells. -/
theorem control_constant_good : (bad [1, 1, 1] 1).length = 0 := by simp [bad]; grind

/-- Falsifier for "variance O(J) forces few bad": half zero, half 2*mu.
    Variance sum is exactly J * mu^2 yet half the shells are bad.
    Variance must be o(J * mu^2), or boundedness + mean must do the job. -/
theorem control_half_bad_variance :
    varSum [0, 2, 0, 2] 1 = 4 ∧ (bad [0, 2, 0, 2] 1).length = 2 := by
  constructor <;> simp [varSum, bad] <;> grind

/-- Boundary: x = mu/2 exactly is bad and pays exactly (mu/2)^2. -/
theorem control_boundary (mu : Rat) (hmu : 0 < mu) :
    (mu / 2) * (mu / 2) <= (mu / 2 - mu) * (mu / 2 - mu) :=
  bad_sq_ge hmu (by grind)

/-- Falsifier for dropping (L): all-zero shells, variance zero, all bad.
    Small variance without positive long mean proves nothing. -/
theorem control_zero_mean :
    varSum [0, 0, 0] 0 = 0 ∧ (bad [0, 0, 0] 1).length = 3 := by
  constructor <;> simp [varSum, bad] <;> grind

#print axioms bad_count_mul_le_varSum
#print axioms good_fraction_of_mean
#print axioms share_forces_middle
#print axioms control_half_bad_variance

end MiraWindows
