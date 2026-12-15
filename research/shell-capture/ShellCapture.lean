import ClippedMass
import Lean.Elab.Tactic.Omega

namespace Erdos460.ClippedMass

/-- Each scale can choose its own tariff. The caller supplies a disjoint
actual-owner partition; this theorem counts the concatenated lists. -/
theorem band_budgets_add (indices : List Nat) (owners : Nat → List Nat)
    (load : Nat → Nat → Nat) (weight tariff goal : Nat → Nat)
    (hT : ∀ i ∈ indices, 0 < tariff i)
    (hpay : ∀ i ∈ indices, tariff i * goal i ≤
      credit (load i) weight (tariff i) (owners i)) :
    work goal indices ≤ work weight (indices.flatMap owners) := by
  induction indices with
  | nil => simp [work]
  | cons i is ih =>
    have hc := credit_le_budget (load i) weight (tariff i) (owners i)
    have hi := Nat.le_of_mul_le_mul_left (Nat.le_trans (hpay i (by simp)) hc)
      (hT i (by simp))
    have ht := ih (fun j hj => hT j (List.mem_cons_of_mem i hj))
      (fun j hj => hpay j (List.mem_cons_of_mem i hj))
    simp [work,List.map_append,List.sum_append] at hi ht ⊢
    omega

/-- Unit-square deficit identity in scaled naturals, without assuming
an upper bound on observed credit x. -/
theorem square_target_le_credit_add_defect (Q x : Nat) :
    Q^2 ≤ 2*Q*x + (Q-x)^2 := by
  by_cases h : x ≤ Q
  · let y := Q-x
    have he : Q = x+y := by dsimp [y]; omega
    change Q^2 ≤ 2*Q*x+y^2
    rw [he]
    rw [show 2*(x+y)*x = 2*((x+y)*x) by rw [Nat.mul_assoc]]
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.add_mul, Nat.mul_add]
    rw [show y*x=x*y by exact Nat.mul_comm _ _]
    omega
  · have hqx : Q ≤ x := by omega
    have h1 : Q*Q ≤ Q*x := Nat.mul_le_mul_left Q hqx
    have ht : Q*x ≤ (2*Q)*x := Nat.mul_le_mul_right x (by omega)
    rw [Nat.pow_succ, Nat.pow_one]
    omega

/-- A one-sided mean-square bound on deficits pays across arbitrary
weights. No per-shell positive estimate is required. -/
theorem weighted_shell_variance (ids : List Nat) (scale : Nat)
    (rate weight : Nat → Nat) :
    scale^2 * work weight ids ≤
      2*scale * work (fun i => weight i * rate i) ids +
      work (fun i => weight i * (scale-rate i)^2) ids := by
  induction ids with
  | nil => simp [work]
  | cons i is ih =>
    have hi := Nat.mul_le_mul_left (weight i) (square_target_le_credit_add_defect scale (rate i))
    simp only [work, List.map_cons, List.sum_cons, Nat.mul_add] at ih ⊢
    rw [Nat.mul_add] at hi
    rw [Nat.mul_comm (weight i) (scale^2),
        ← Nat.mul_assoc (weight i) (2*scale) (rate i),
        Nat.mul_comm (weight i) (2*scale),
        Nat.mul_assoc (2*scale) (weight i) (rate i)] at hi
    omega

end Erdos460.ClippedMass

#print axioms Erdos460.ClippedMass.band_budgets_add
#print axioms Erdos460.ClippedMass.square_target_le_credit_add_defect
#print axioms Erdos460.ClippedMass.weighted_shell_variance
