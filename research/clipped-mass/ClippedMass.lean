import Init
import Lean.Elab.Tactic.Omega

namespace Erdos460.ClippedMass

def work (w : Nat → Nat) (ids : List Nat) := (ids.map w).sum

def credit (load weight : Nat → Nat) (T : Nat) (owners : List Nat) :=
  work (fun a => min (load a) (T * weight a)) owners

def excess (load weight : Nat → Nat) (T : Nat) (owners : List Nat) :=
  work (fun a => load a - T * weight a) owners

theorem clip_add_excess (load weight : Nat → Nat) (T : Nat) (owners : List Nat) :
    credit load weight T owners + excess load weight T owners = work load owners := by
  induction owners with
  | nil => rfl
  | cons a as ih =>
    simp only [credit, excess, work, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem credit_mono (f g w : Nat → Nat) (T : Nat) (owners : List Nat)
    (hle : ∀ a ∈ owners, f a ≤ g a) : credit f w T owners ≤ credit g w T owners := by
  induction owners with
  | nil => exact Nat.le_refl 0
  | cons a as ih =>
    have hh := hle a (by simp)
    have ht := ih (fun b hb => hle b (List.mem_cons_of_mem a hb))
    simp only [credit,work,List.map_cons,List.sum_cons] at ht ⊢
    omega

theorem credit_le_budget (load weight : Nat → Nat) (T : Nat) (owners : List Nat) :
    credit load weight T owners ≤ T * work weight owners := by
  induction owners with
  | nil => simp [credit,work]
  | cons a as ih =>
    simp only [credit,work,List.map_cons,List.sum_cons,Nat.mul_add] at ih ⊢
    omega

def pay (w : Nat → Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | cap, p :: ps => min cap (w p) + pay w (cap-w p) ps

/-- A local prime list can realize its clipped weight constructively:
pay each prime as much as possible, stopping when the cap runs out. -/
theorem pay_eq_clip (w : Nat → Nat) (cap : Nat) (ps : List Nat) :
    pay w cap ps = min cap (work w ps) := by
  induction ps generalizing cap with
  | nil => simp [pay,work]
  | cons a as ih =>
    simp only [pay,work,List.map_cons,List.sum_cons,ih]
    omega

def ownerLoad (owner w : Nat → Nat) (a : Nat) (ps : List Nat) :=
  work (fun p => if owner p = a then w p else 0) ps

/-- For a fixed list of distinct genuine primes, a proposed subcollection
never pays more than the entire available collection. -/
theorem ownerLoad_filter_le (owner w : Nat → Nat) (a : Nat)
    (chosen : Nat → Bool) (ps : List Nat) :
    ownerLoad owner w a (ps.filter chosen) ≤ ownerLoad owner w a ps := by
  induction ps with
  | nil => exact Nat.le_refl 0
  | cons p ps ih =>
    cases hh : chosen p <;> simp [ownerLoad,work,hh] at ih ⊢ <;> omega

/-- A sparse subcollection is enough: certify its clipped mass, not a
full rejection cover. The same list of actual owners defines both sides. -/
theorem partial_owner_certificate (owner primeWeight weight : Nat → Nat)
    (T budget : Nat) (owners ps : List Nat) (chosen : Nat → Bool)
    (h : budget ≤ credit (fun a => ownerLoad owner primeWeight a (ps.filter chosen)) weight T owners) :
    budget ≤ T*work weight owners := by
  exact Nat.le_trans h (credit_le_budget _ _ _ _)

/-- A finite one-sided band proof can ignore every unchosen prime.
Bounds from independently certified disjoint bands add. -/
theorem credit_append (load weight : Nat → Nat) (T : Nat) (as bs : List Nat) :
    credit load weight T (as ++ bs) =
      credit load weight T as + credit load weight T bs := by
  simp [credit,work,List.map_append,List.sum_append]

/-- Losing a fixed multiplicative factor in the tariff loses at most
that factor in the credited mass. -/
theorem credit_tariff_factor (load weight : Nat → Nat) (T k : Nat)
    (hk : 1 ≤ k) (owners : List Nat) :
    credit load weight (k*T) owners ≤ k * credit load weight T owners := by
  induction owners with
  | nil => simp [credit,work]
  | cons a as ih =>
    have h : min (load a) ((k*T)*weight a) ≤ k*min (load a) (T*weight a) := by
      by_cases hle : load a ≤ T*weight a
      · rw [Nat.min_eq_left hle]
        have z := Nat.mul_le_mul_right (load a) hk
        exact Nat.le_trans (Nat.min_le_left _ _) (by simpa using z)
      · rw [Nat.min_eq_right (by omega : T*weight a ≤ load a)]
        rw [← Nat.mul_assoc]
        exact Nat.min_le_right _ _
    simp only [credit,work,List.map_cons,List.sum_cons,Nat.mul_add] at ih ⊢
    omega

end Erdos460.ClippedMass

#print axioms Erdos460.ClippedMass.clip_add_excess
#print axioms Erdos460.ClippedMass.credit_mono
#print axioms Erdos460.ClippedMass.pay_eq_clip
#print axioms Erdos460.ClippedMass.ownerLoad_filter_le
#print axioms Erdos460.ClippedMass.partial_owner_certificate
#print axioms Erdos460.ClippedMass.credit_append

#print axioms Erdos460.ClippedMass.credit_tariff_factor
