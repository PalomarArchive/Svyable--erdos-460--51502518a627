import research.LateCuts

/-! Summing the group inequalities over chronological cutoffs removes
the reciprocal weights without losing a factor for the spread of offsets. -/
namespace Erdos460.Packed.Reuse.Cut
open Erdos460.Acquisition
open Classical

variable {n B : Nat} {S T U : SetN}

theorem prefix_sum (n a : Nat) (ha : a ≤ n) (x : Rat) :
    total n (fun i => if i < a then x else 0) = (a:Rat)*x := by
  induction n generalizing a with
  | zero =>
    have : a = 0 := by omega
    subst a
    simp [total]
  | succ n ih =>
    by_cases h : a ≤ n
    · rw [total,ih a h,ite_eq_right (by omega : ¬ n < a),Rat.add_zero]
    · have he : a = n+1 := by omega
      subst a
      have heq : total n (fun i => if i < n+1 then x else 0) =
          total n (fun i => if i < n then x else 0) := by
        apply eqsum
        intro i hi
        rw [ite_eq_left (by omega : i < n+1),ite_eq_left hi]
      rw [total,heq,ih n (Nat.le_refl _),ite_eq_left (Nat.lt_succ_self _),Rat.natCast_add]
      grind

def after (A : SetN) (i : Nat) : SetN := fun a => A a ∧ i < a

theorem layer_pay (n : Nat) (c : Weight) (A : SetN) :
    total n (fun i => pay n c (after A i)) = pay n (fun a => (a:Rat)*c a) A := by
  unfold pay
  rw [swap]
  apply eqsum
  intro a ha
  by_cases h : A a
  · simp only [after,h,true_and,ite_true]
    exact prefix_sum n a (Nat.le_of_lt ha) _
  · simp [after,h]

/-- Chronology saves a full reciprocal term on every distinct neighbor. -/
theorem layer_targets (n : Nat) (S U A : SetN) :
    total n (fun i => mass n (touched n S U (after A i))) + mass n (touched n S U A)
      ≤ count n (touched n S U A) := by
  unfold mass count pay
  rw [swap,← add]
  apply mono
  intro d hd
  by_cases h : touched n S U A d
  · have hw : ∀ i, touched n S U (after A i) d → i < d-1 := by
      rintro i ⟨_,a,ha,he⟩
      have := ha.2
      have := he.2.1
      omega
    have hm := mono (n := n) (f := fun i => bill (touched n S U (after A i)) d)
        (g := fun i => if i < d-1 then w d else 0) (by
      intro i _
      by_cases ht : touched n S U (after A i) d
      · rw [bill,ite_eq_left ht,ite_eq_left (hw i ht)]
        exact Rat.le_refl
      · rw [bill,ite_eq_right ht]
        split
        · exact wn _
        · exact Rat.le_refl)
    rw [prefix_sum _ _ (by omega)] at hm
    rw [bill,ite_eq_left h,ite_eq_left h]
    obtain ⟨_,a,_,he⟩ := h
    have := he.2.1
    have hd0 : 0 < d := by omega
    have hcast : ((d-1:Nat):Rat) + 1 = (d:Rat) := by
      rw [← show ((1:Nat):Rat) = 1 by rfl,← Rat.natCast_add,Nat.sub_add_cancel hd0]
    have hh := cancel hd0
    rw [← hcast,Rat.add_mul,Rat.one_mul] at hh
    exact Rat.le_trans (Rat.add_le_add_right.mpr hm) (by rw [hh]; exact Rat.le_refl)
  · have hm : ∀ i, ¬ touched n S U (after A i) d := by
      rintro i ⟨hu,a,ha,he⟩
      exact h ⟨hu,a,ha.1,he⟩
    simp only [bill,hm,h,ite_false,zeros,Rat.add_zero]
    exact Rat.le_refl

theorem weighted_hall (h : Joint n B S T U) (A : SetN) (ha : sub A (owners n S U)) :
    pay n (fun a => (a:Rat)*price n B S a) A + mass n (touched n S U A) ≤
      count n (touched n S U A) := by
  have hh := mono (n := n) (fun i _ => h.groups (after A i)
    (fun a he => ha a he.1))
  rw [layer_pay] at hh
  exact Rat.le_trans (Rat.add_le_add_right.mpr hh) (layer_targets _ _ _ _)

/-- Every nonempty group must have strictly more than B times its size
in distinct later neighbors. No common magnitude restriction on owners. -/
theorem hall (h : Joint n B S T U) (A : SetN) (ha : sub A (owners n S U)) :
    (B:Rat)*count n A + mass n (touched n S U A) ≤ count n (touched n S U A) := by
  apply Rat.le_trans _ (weighted_hall h A ha)
  apply Rat.add_le_add_right.mpr
  unfold count pay
  rw [← scale_sum]
  apply mono
  intro a _
  by_cases he : A a
  · obtain ⟨d,_,hg,_⟩ := ha a he
    rw [ite_eq_left he,ite_eq_left he,Rat.mul_one]
    simp only [price,bill,ite_eq_left hg]
    have ht := Rat.mul_nonneg (Rat.natCast_nonneg (a := a))
      (nonneg (n := n) (fun p _ => tax_nn n (positive S) a p))
    rw [← Rat.mul_assoc, Rat.mul_comm (a:Rat) (B:Rat), Rat.mul_assoc, Rat.mul_add (a:Rat),cancel hg.1]
    rw [Rat.mul_add,Rat.mul_one]
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := B)) ht
    grind
  · simp [he]

#print axioms layer_pay
#print axioms layer_targets
#print axioms weighted_hall
#print axioms hall
end Erdos460.Packed.Reuse.Cut
