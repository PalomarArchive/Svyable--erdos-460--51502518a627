import DelayOwnership
import Lean.Elab.Tactic.Omega

namespace Erdos460.DelayOwnership

/-- A conflict prime on two marks is bounded by their offset gap. -/
theorem conflict_dvd_gap {n a b r : Nat} (han : a < n) (hba : b < a)
    (h₁ : r ∣ n-a) (h₂ : r ∣ n-b) : r ∣ a-b := by
  have h := Nat.dvd_sub h₂ h₁
  have he : n-b-(n-a) = a-b := by omega
  simpa only [he] using h

/-- Finite CRT target: cap the primes on the proposed owner and the
following rejection. Only the distinguished prime may divide a difference
with any earlier mark; on the proposed owner its earlier hits are unpaid
because they were not selected. The next row forces that prime. -/
theorem selected_and_forced {n a e p : Nat} {B : Nat → Prop}
    (hB : Saturated n B) (ha0 : 0 < a) (hae : a < e) (hen : e < n)
    (hp : PrimeLike p) (hpa : p ∣ n-a) (hpe : p ∣ n-e)
    (hcapA : ∀ r, PrimeLike r → r ≤ a → r ∣ n-a → r = p)
    (hcapE : ∀ r, PrimeLike r → r ≤ e → r ∣ n-e → r = p)
    (hmiss : ∀ b, b < a → (b = 0 ∨ B b) → ¬ p ∣ n-b) :
    B a ∧ ¬ B e ∧
      (∀ b r, b < e → (b = 0 ∨ B b) → PrimeLike r →
        r ∣ n-e → r ∣ n-b → r = p) := by
  have han : a < n := by omega
  have ha : B a := (hB a ha0 han).mpr fun b hb hbs => by
    apply Classical.byContradiction
    intro hnc
    change Nat.gcd (n-a) (n-b) ≠ 1 at hnc
    have hgp := Nat.gcd_pos_of_pos_left (n-b) (by omega : 0 < n-a)
    obtain ⟨r,hr,hrg⟩ := prime_factor_exists _ (by omega : 1 < Nat.gcd (n-a) (n-b))
    have hra := Nat.dvd_trans hrg (Nat.gcd_dvd_left _ _)
    have hrb := Nat.dvd_trans hrg (Nat.gcd_dvd_right _ _)
    have hle := Nat.le_of_dvd (by omega : 0 < a-b) (conflict_dvd_gap han hb hra hrb)
    have hEq := hcapA r hr (by omega) hra
    exact hmiss b hb hbs (hEq ▸ hrb)
  have he : ¬ B e := by
    intro he
    have hc := (hB e (by omega) hen).mp he a hae (Or.inr ha)
    change Nat.gcd (n-e) (n-a) = 1 at hc
    have h := Nat.dvd_gcd hpe hpa
    rw [hc] at h
    have hh := Nat.le_of_dvd (by decide : 0 < (1:Nat)) h
    have := hp.1
    omega
  refine ⟨ha,he,?_⟩
  intro b r hb _ hr hre hrb
  have hle := Nat.le_of_dvd (by omega : 0 < e-b) (conflict_dvd_gap hen hb hre hrb)
  exact hcapE r hr (by omega) hre

/-- If a=d+2Jp and the tariff T is at most J, the cross-multiplied
inequality 2Tp ≤ a gives excess at least 1/(2p). -/
theorem half_charge_crossmul (d J p T : Nat) (hT : T ≤ J) :
    2*T*p ≤ d+2*J*p := by
  have h := Nat.mul_le_mul_right p (Nat.mul_le_mul_left 2 hT)
  omega

theorem coprime_list_prod (a : Nat) (ps : List Nat)
    (h : ∀ p ∈ ps, a.Coprime p) : a.Coprime ps.prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    exact (h p (by simp)).mul_right (ih (fun q hq => h q (List.mem_cons_of_mem p hq)))

theorem coprime_product_dvd (x : Nat) (ps : List Nat)
    (hp : ps.Pairwise Nat.Coprime) (hd : ∀ p ∈ ps, p ∣ x) : ps.prod ∣ x := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.pairwise_cons] at hp
    exact (coprime_list_prod p ps hp.1).mul_dvd_of_dvd_of_dvd
      (hd p (by simp)) (ih hp.2 (fun q hq => hd q (List.mem_cons_of_mem p hq)))

/-- A single rejected offset cannot hide arbitrarily many large dormant
primes at a fixed endpoint: their whole product divides its mark. -/
theorem single_rejection_power_bound {n d L : Nat} (hdn : d < n)
    (ps : List Nat) (hp : ps.Pairwise Nat.Coprime)
    (hlarge : ∀ p ∈ ps, L ≤ p) (hd : ∀ p ∈ ps, p ∣ n-d) :
    L ^ ps.length ≤ n-d := by
  have h := Nat.le_of_dvd (by omega : 0 < n-d) (coprime_product_dvd (n-d) ps hp hd)
  apply Nat.le_trans _ h
  clear h hd hp
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.length_cons, Nat.pow_succ, List.prod_cons]
    rw [Nat.mul_comm p]
    exact Nat.mul_le_mul (ih (fun q hq => hlarge q (List.mem_cons_of_mem p hq)))
      (hlarge p (by simp))

end Erdos460.DelayOwnership

#print axioms Erdos460.DelayOwnership.conflict_dvd_gap
#print axioms Erdos460.DelayOwnership.selected_and_forced
#print axioms Erdos460.DelayOwnership.half_charge_crossmul

#print axioms Erdos460.DelayOwnership.single_rejection_power_bound
