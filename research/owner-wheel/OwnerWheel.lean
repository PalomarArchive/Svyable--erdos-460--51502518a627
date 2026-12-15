import QuarterRough
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

set_option warningAsError true

namespace Erdos460.HalfRough

/-- With a fixed earlier owner, every witness prime has just one quarter-rough target. -/
def OwnerTarget (n b p : ℕ) : Prop :=
  p.Prime ∧ 0 < b ∧ b + 2*p < n ∧ p ∣ n-b ∧ Quarter n (b+2*p)

/-- Reverse the candidate-side wheel: all witnesses billed to b avoid the
same second residue modulo every small prime q dividing the endpoint. -/
theorem owner_wheel {n b p q : ℕ} (h : OwnerTarget n b p)
    (hq : q.Prime) (hqn : q ∣ n) (hsmall : b + 2*p ≥ 4*q) :
    ¬ q ∣ p ∧ ¬ q ∣ b+2*p := by
  obtain ⟨hp,hb,han,hpd,hrough⟩ := h
  have he : n-b = (n-(b+2*p))+2*p := by omega
  have hpa : p ∣ n-(b+2*p) := by
    have hd := Nat.dvd_sub hpd (dvd_mul_left p 2)
    rwa [he, Nat.add_sub_cancel] at hd
  refine ⟨?_,?_⟩
  · intro hqp
    have := hrough q hq (hqp.trans hpa)
    omega
  · intro hqa
    have := hrough q hq (Nat.dvd_sub hqn hqa)
    omega

/-- In the 3-wheel every prime billed to an owner occupies one residue,
so distinct witness primes are spaced by at least three. -/
theorem owner_wheel_three {n b p r : ℕ}
    (hp : OwnerTarget n b p) (hr : OwnerTarget n b r)
    (hn : 3 ∣ n) (hb : ¬ 3 ∣ b)
    (hps : 12 ≤ b+2*p) (hrs : 12 ≤ b+2*r) :
    p % 3 = r % 3 := by
  obtain ⟨hp₁,hp₂⟩ := owner_wheel hp (by decide : Nat.Prime 3) hn hps
  obtain ⟨hr₁,hr₂⟩ := owner_wheel hr (by decide : Nat.Prime 3) hn hrs
  simp only [Nat.dvd_iff_mod_eq_zero] at hp₁ hp₂ hr₁ hr₂ hb
  rw [Nat.add_mod b (2*p), Nat.mul_mod 2 p] at hp₂
  rw [Nat.add_mod b (2*r), Nat.mul_mod 2 r] at hr₂
  change (b % 3 + (2*(p % 3)) % 3) % 3 ≠ 0 at hp₂
  change (b % 3 + (2*(r % 3)) % 3) % 3 ≠ 0 at hr₂
  have hb' : b % 3 = 1 ∨ b % 3 = 2 := by omega
  have hp' : p % 3 = 1 ∨ p % 3 = 2 := by omega
  have hr' : r % 3 = 1 ∨ r % 3 = 2 := by omega
  rcases hb' with h | h <;> rcases hp' with h' | h' <;>
    rcases hr' with h'' | h'' <;> simp_all

theorem owner_wheel_three_spacing {n b p r : ℕ}
    (hp : OwnerTarget n b p) (hr : OwnerTarget n b r)
    (hn : 3 ∣ n) (hb : ¬ 3 ∣ b)
    (hps : 12 ≤ b+2*p) (hrs : 12 ≤ b+2*r) (hpr : p < r) :
    (b+2*p)+12 ≤ b+2*r := by
  have hmod := owner_wheel_three hp hr hn hb hps hrs
  have plt := hp.2.2.2.2 p hp.1 (by
    have hd := Nat.dvd_sub hp.2.2.2.1 (dvd_mul_left p 2)
    rwa [show n-b = (n-(b+2*p))+2*p by have := hp.2.2.1; omega,
      Nat.add_sub_cancel] at hd)
  have rlt := hr.2.2.2.2 r hr.1 (by
    have hd := Nat.dvd_sub hr.2.2.2.1 (dvd_mul_left r 2)
    rwa [show n-b = (n-(b+2*r))+2*r by have := hr.2.2.1; omega,
      Nat.add_sub_cancel] at hd)
  obtain ⟨u, hu⟩ := hp.1.odd_of_ne_two (by omega)
  obtain ⟨v, hv⟩ := hr.1.odd_of_ne_two (by omega)
  omega

/-- For primes above the primorial wheel, the two coprimality tests transfer
from the candidate/owner to two neighboring odd cofactors. -/
theorem owner_twin_cofactors {n b p k q : ℕ}
    (h : OwnerTarget n b p) (hk : n-(b+2*p) = p*k)
    (hqb : ¬ q ∣ n-b) (hq : q.Prime) (hsmall : b+2*p ≥ 4*q) :
    ¬ q ∣ k ∧ ¬ q ∣ k+2 := by
  obtain ⟨_,_,han,_,hrough⟩ := h
  refine ⟨?_,?_⟩
  · intro hqk
    have hd : q ∣ n-(b+2*p) := by rw [hk]; exact dvd_mul_of_dvd_right hqk p
    have := hrough q hq hd
    omega
  · have he : n-b = p*(k+2) := by
      have hh : n-b = n-(b+2*p)+2*p := by omega
      rw [hh,hk]
      ring
    intro hqk
    exact hqb (he ▸ dvd_mul_of_dvd_right hqk p)

/-- Reindex the exact rejection statement by a positive owner and
its witness prime. The factor restriction is on the rejected mark,
not on the selected owner's mark. -/
theorem primorial_owner_transfer {n a Y : ℕ} {B : ℕ → Prop}
    (hG : Greedy true n B) (he : n % 2 = 0) (ha : 8 ≤ a) (han : a < n)
    (hc : Quarter n a) (hcap : ∀ p, p.Prime → p ∣ n → p ≤ Y)
    (hY : 3*Y < a) :
    ¬ B a ↔ ∃ b p, B b ∧ OwnerTarget n b p ∧ a = b+2*p ∧ 2*b < a := by
  rw [primorial_quarter_omitted_iff hG he ha han hc hcap hY]
  constructor
  · rintro ⟨p,hp,hpd,hp2,hB,hhalf⟩
    set b := a-2*p with hb
    have heq : a = b+2*p := by omega
    have hpos := ((hG b).mp hB).1
    have hd : p ∣ n-b := by
      rw [show n-b=(n-a)+2*p by omega]
      exact Nat.dvd_add hpd (dvd_mul_left _ _)
    exact ⟨b,p,hB,⟨hp,hpos,heq ▸ han,hd,heq ▸ hc⟩,heq,hhalf⟩
  · rintro ⟨b,p,hB,⟨hp,_,_,hpd,_⟩,heq,hhalf⟩
    have hd := Nat.dvd_sub hpd (dvd_mul_left p 2)
    rw [show n-b=(n-a)+2*p by omega, Nat.add_sub_cancel] at hd
    refine ⟨p,hp,hd,by omega,?_,by omega⟩
    rwa [show a-2*p=b by omega]

/-- Rows billed to one actual owner lose all but one of every twelve
slots in any interval above the 3-wheel threshold. -/
theorem owner_interval_capacity {n b L U : ℕ} (A : Finset ℕ)
    (hn : 3 ∣ n) (hb : ¬ 3 ∣ b)
    (hA : ∀ a ∈ A, L ≤ a ∧ a ≤ U ∧ 12 ≤ a ∧
      ∃ p, OwnerTarget n b p ∧ a = b+2*p) :
    A.card ≤ (U-L)/12+1 := by
  rw [← Finset.card_range ((U-L)/12+1)]
  apply Finset.card_le_card_of_injOn (fun a => (a-L)/12)
  · intro a ha
    have h := hA a ha
    change (a-L)/12 ∈ Finset.range ((U-L)/12+1)
    simp only [Finset.mem_range]
    omega
  · intro a ha c hc heq
    change (a-L)/12 = (c-L)/12 at heq
    obtain ⟨hal,hau,has,p,hp,hea⟩ := hA a ha
    obtain ⟨hcl,hcu,hcs,r,hr,hec⟩ := hA c hc
    rcases lt_trichotomy a c with hac | he | hca
    · have hspace := owner_wheel_three_spacing hp hr hn hb
        (by omega) (by omega) (by omega)
      omega
    · exact he
    · have hspace := owner_wheel_three_spacing hr hp hn hb
        (by omega) (by omega) (by omega)
      omega

#print axioms owner_interval_capacity
#print axioms primorial_owner_transfer
#print axioms owner_wheel
#print axioms owner_wheel_three
#print axioms owner_wheel_three_spacing
#print axioms owner_twin_cofactors
end Erdos460.HalfRough
