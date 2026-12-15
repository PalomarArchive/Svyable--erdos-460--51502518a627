import research.AcquisitionFixedPoint

/-! A static packing certificate for the strict anchored sum in Erdős 460.
    All sums below are exact rational sums. -/
namespace Erdos460.Packed
open Erdos460.Acquisition
open Classical

def total : Nat → (Nat → Rat) → Rat
  | 0, _ => 0
  | n+1, f => total n f + f n

theorem mono {n : Nat} {f g : Nat → Rat} (h : ∀ i, i < n → f i ≤ g i) :
    total n f ≤ total n g := by
  induction n with
  | zero => exact Rat.le_refl
  | succ n ih =>
    have h₁ := ih fun i hi => h i (by omega)
    have h₂ := h n (by omega)
    simp only [total]
    grind

theorem eqsum {n : Nat} {f g : Nat → Rat} (h : ∀ i, i < n → f i = g i) :
    total n f = total n g :=
  Rat.le_antisymm (mono fun i hi => (h i hi) ▸ Rat.le_refl)
    (mono fun i hi => (h i hi) ▸ Rat.le_refl)

@[simp] theorem zeros (n : Nat) : total n (fun _ => 0) = 0 := by
  induction n <;> simp_all [total, Rat.add_zero]

theorem nonneg {n : Nat} {f : Nat → Rat} (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ total n f := (zeros n) ▸ mono (f := fun _ => 0) h

theorem add (n : Nat) (f g : Nat → Rat) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n <;> simp_all only [total] <;> grind

theorem swap (n m : Nat) (f : Nat → Nat → Rat) :
    total n (fun i => total m (f i)) = total m (fun j => total n (fun i => f i j)) := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total, ih, add]

theorem one_le {n i : Nat} {f : Nat → Rat} (hi : i < n)
    (h : ∀ j, j < n → 0 ≤ f j) : f i ≤ total n f := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hn := h n (by omega)
    have hp := nonneg (n := n) (f := f) fun j hj => h j (by omega)
    rw [total]
    by_cases e : i = n
    · subst i; grind
    · have := ih (by omega) fun j hj => h j (by omega)
      grind

theorem single {n i : Nat} {f : Nat → Rat} (hi : i < n)
    (h : ∀ j, j < n → j ≠ i → f j = 0) : total n f = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [total]
    by_cases e : i = n
    · subst i
      rw [eqsum (g := fun _ => 0) (fun j hj => h j (by omega) (by omega)), zeros,
        Rat.zero_add]
    · rw [h n (by omega) (Ne.symm e), Rat.add_zero]
      exact ih (by omega) fun j hj => h j (by omega)

theorem extend {m n : Nat} {f : Nat → Rat} (hm : m ≤ n) (h : ∀ j, 0 ≤ f j) :
    total m f ≤ total n f := by
  induction n with
  | zero => rw [show m = 0 by omega]; exact Rat.le_refl
  | succ n ih =>
    by_cases e : m = n+1
    · subst m; exact Rat.le_refl
    · have := ih (by omega)
      have := h n
      rw [total]; grind

def w (d : Nat) : Rat := 1 / (d : Rat)

theorem wpos {d : Nat} (h : 0 < d) : 0 < w d := by
  rw [w, Rat.div_def, Rat.one_mul, Rat.inv_pos, Rat.natCast_pos]; exact h

theorem wmono {a b : Nat} (ha : 0 < a) (h : a ≤ b) : w b ≤ w a := by
  have pa := Rat.natCast_pos.mpr ha
  have pb := Rat.natCast_pos.mpr (show 0 < b by omega)
  have hab := Rat.natCast_le_natCast.mpr h
  apply Rat.le_of_mul_le_mul_right _ pb
  have hh := Rat.mul_le_mul_of_nonneg_left hab (Rat.le_of_lt (wpos ha))
  unfold w at *
  rw [Rat.div_mul_cancel (Rat.lt_iff_le_and_ne.mp pa).2.symm] at hh
  rwa [Rat.div_mul_cancel (Rat.lt_iff_le_and_ne.mp pb).2.symm]

/-- One price for each integer in the dyadic block [2^k,2^(k+1)). -/
def scale (k : Nat) := 2^k * k * (k+1)
def toll (p : Nat) : Rat := if p < 2 then 0 else w (scale p.log2)

theorem kpos {p : Nat} (hp : 2 ≤ p) : 0 < p.log2 := by
  apply Classical.byContradiction; intro h
  have hh := (Nat.log2_lt (show p ≠ 0 by omega) (k := 1)).mp (by omega)
  omega

theorem scale_pos {k : Nat} (hk : 0 < k) : 0 < scale k :=
  Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) hk) (by omega)

theorem toll_nonneg (p : Nat) : 0 ≤ toll p := by
  unfold toll
  split
  · exact Rat.le_refl
  · exact Rat.le_of_lt (wpos (scale_pos (kpos (by omega))))

theorem block {k : Nat} (hk : 0 < k) (j : Nat) (hj : j ≤ 2^k) :
    total (2^k+j) toll = total (2^k) toll + (j : Rat) * w (scale k) := by
  induction j with
  | zero => simp [Rat.add_zero]
  | succ j ih =>
    have ha := Nat.pow_le_pow_right (show 0 < 2 by decide) hk
    have he : (2^k+j).log2 = k :=
      (Nat.log2_eq_iff (by omega)).mpr ⟨by omega, by rw [Nat.pow_succ]; omega⟩
    rw [← Nat.add_assoc, total, ih (by omega), toll, ite_eq_right (by omega), he,
      Rat.natCast_add]
    grind

theorem block_cost {k : Nat} (hk : 0 < k) :
    ((2^k : Nat) : Rat) * w (scale k) + w (k+1) = w k := by
  have hp : ((2^k : Nat) : Rat) ≠ 0 :=
    (Rat.lt_iff_le_and_ne.mp (Rat.natCast_pos.mpr (Nat.pow_pos (by decide : 0 < 2)))).2.symm
  have hq : (k : Rat) ≠ 0 := (Rat.lt_iff_le_and_ne.mp (Rat.natCast_pos.mpr hk)).2.symm
  have hr : ((k+1 : Nat) : Rat) ≠ 0 :=
    (Rat.lt_iff_le_and_ne.mp (Rat.natCast_pos.mpr (by omega))).2.symm
  have hs := Rat.div_mul_cancel (a := 1) (b := (scale k : Rat))
    (Rat.lt_iff_le_and_ne.mp (Rat.natCast_pos.mpr (scale_pos hk))).2.symm
  have ht := Rat.div_mul_cancel (a := 1) hr
  have hu := Rat.div_mul_cancel (a := 1) hq
  simp only [w, scale, Rat.natCast_mul, Rat.natCast_add] at *
  grind

theorem dyadic {k : Nat} (hk : 0 < k) :
    total (2^k) toll + w k = 1 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases e : k = 0
    · subst k; decide +kernel
    · have h := ih (by omega)
      rw [Nat.pow_succ, Nat.mul_two, block (by omega) _ (Nat.le_refl _),
        Rat.add_assoc, block_cost (by omega)]
      exact h

theorem toll_bound (n : Nat) : total n toll ≤ 1 := by
  by_cases e : n = 0
  · subst n; decide
  have lt := (Nat.log2_lt e (k := n.log2+1)).mp (by omega)
  have h := extend (Nat.le_of_lt lt) toll_nonneg
  have g := dyadic (show 0 < n.log2+1 by omega)
  have := wpos (show 0 < n.log2+1 by omega)
  grind

#print axioms toll_bound
end Erdos460.Packed
