import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.NormNum

set_option warningAsError true

namespace Erdos460.HalfRough

def Active (anchor : Bool) (B : ℕ → Prop) (b : ℕ) : Prop :=
  B b ∨ (anchor = true ∧ b = 0)

/-- Exactly the strict positive-offset greedy rule, with an optional tested offset zero. -/
def Greedy (anchor : Bool) (n : ℕ) (B : ℕ → Prop) : Prop :=
  ∀ a, B a ↔ 0 < a ∧ a < n ∧
    ∀ b < a, Active anchor B b → Nat.Coprime (n-a) (n-b)

def Candidate (n a : ℕ) : Prop :=
  ∀ p, p.Prime → p ∣ n-a → a < 2*p

def reserve (anchor : Bool) (n : ℕ) : ℕ :=
  if n % 2 = 1 then 1 else if anchor then 0 else 2

private lemma consecutive_coprime (n : ℕ) : Nat.Coprime n (n+1) := by
  simp

theorem reserve_active_even {anchor : Bool} {n : ℕ} {B : ℕ → Prop}
    (hG : Greedy anchor n B) (hn : 4 ≤ n) :
    Active anchor B (reserve anchor n) ∧ 2 ∣ n-reserve anchor n ∧ reserve anchor n ≤ 2 := by
  by_cases ho : n % 2 = 1
  · have h1 : B 1 := by
      apply (hG 1).2
      refine ⟨by omega,by omega,?_⟩
      intro b hb _
      have hb0 : b = 0 := by omega
      subst b
      have he : n-0 = (n-1)+1 := by omega
      simpa only [he] using consecutive_coprime (n-1)
    simp [reserve, ho]
    exact ⟨Or.inl h1, by omega⟩
  · cases anchor
    · have h2 : B 2 := by
        apply (hG 2).2
        refine ⟨by omega,by omega,?_⟩
        intro b hb hbA
        have hbp : 0 < b := by
          rcases hbA with hbB | ⟨hf,_⟩
          · exact ((hG b).mp hbB).1
          · cases hf
        have hb1 : b=1 := by omega
        subst b
        have he : n-1 = (n-2)+1 := by omega
        rw [he]
        exact consecutive_coprime (n-2)
      simp [reserve,ho,Active,h2]
      omega
    · simp [reserve,ho,Active]
      omega

private theorem active_coprime {anchor : Bool} {n : ℕ} {B : ℕ → Prop}
    (hG : Greedy anchor n B) {a b : ℕ} (hlt : a < b)
    (ha : Active anchor B a) (hb : Active anchor B b) : Nat.Coprime (n-b) (n-a) := by
  rcases hb with hb | ⟨_,hb0⟩
  · exact ((hG b).mp hb).2.2 a hlt ha
  · omega

theorem reserve_unique_even {anchor : Bool} {n : ℕ} {B : ℕ → Prop}
    (hG : Greedy anchor n B) (hn : 4 ≤ n)
    {b : ℕ} (hb : Active anchor B b) (h₂ : 2 ∣ n-b) : b = reserve anchor n := by
  obtain ⟨hr,hr₂,_⟩ := reserve_active_even hG hn
  rcases lt_trichotomy b (reserve anchor n) with h | h | h
  · exact False.elim ((Nat.Prime.not_coprime_iff_dvd.mpr ⟨2,Nat.prime_two,hr₂,h₂⟩)
      (active_coprime hG h hb hr))
  · exact h
  · exact False.elim ((Nat.Prime.not_coprime_iff_dvd.mpr ⟨2,Nat.prime_two,h₂,hr₂⟩)
      (active_coprime hG h hr hb))

/-- Exact losses in the enlarged candidate band are primes shifted by the even reserve. -/
theorem candidate_omitted_iff {anchor : Bool} {n a : ℕ} {B : ℕ → Prop}
    (hG : Greedy anchor n B) (ha : 4 ≤ a) (han : a < n) (hc : Candidate n a) :
    ¬ B a ↔ ∃ p : ℕ, p.Prime ∧ p ∣ n-reserve anchor n ∧ a = reserve anchor n+p := by
  constructor
  · intro hno
    have hbad : ¬ ∀ b < a, Active anchor B b → Nat.Coprime (n-a) (n-b) :=
      fun h => hno ((hG a).2 ⟨by omega,han,h⟩)
    push Not at hbad
    obtain ⟨b,hba,hb,hcopp⟩ := hbad
    obtain ⟨p,hp,hpa,hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcopp
    have hpgt := hc p hp hpa
    have he : (n-b)-(n-a) = a-b := by omega
    have hpd : p ∣ a-b := by rw [← he]; exact Nat.dvd_sub hpb hpa
    have hgap : a-b = p := by
      obtain ⟨k,hk⟩ := hpd
      have hk0 : k ≠ 0 := by intro hz; simp [hz] at hk; omega
      have hk1 : k ≤ 1 := by
        by_contra! h
        have hmul := Nat.mul_le_mul_left p (show 2 ≤ k by omega)
        omega
      have hk' : k = 1 := by omega
      simpa [hk'] using hk
    have hnodd : ¬ 2 ∣ n-a := by
      intro htwo
      have := hc 2 Nat.prime_two htwo
      omega
    have hp2 : p ≠ 2 := by intro eq; exact hnodd (eq ▸ hpa)
    have hpo := hp.odd_of_ne_two hp2
    obtain ⟨k,hk⟩ := hpo
    have hbe : 2 ∣ n-b := by omega
    have hbr := reserve_unique_even hG (by omega) hb hbe
    rw [hbr] at hpb hgap
    exact ⟨p,hp,hpb,by omega⟩
  · rintro ⟨p,hp,hpdiv,he⟩ hsel
    obtain ⟨hr,_,hrle⟩ := reserve_active_even hG (by omega)
    have hra : reserve anchor n < a := by omega
    have hd : n-a = (n-reserve anchor n)-p := by omega
    have hdiv : p ∣ n-a := by rw [hd]; exact Nat.dvd_sub hpdiv (dvd_refl p)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hdiv,hpdiv⟩)
      (((hG a).mp hsel).2.2 _ hra hr)

theorem primorial_half_rough_forced {n a Y : ℕ} {B : ℕ → Prop}
    (hG : Greedy true n B) (he : n % 2 = 0) (ha : 4 ≤ a) (han : a < n)
    (hc : Candidate n a) (hcap : ∀ p, p.Prime → p ∣ n → p ≤ Y)
    (hY : Y < a) : B a := by
  by_contra hno
  obtain ⟨p,hp,hpd,hae⟩ := (candidate_omitted_iff hG ha han hc).mp hno
  have hr : reserve true n = 0 := by simp [reserve,he]
  simp [hr] at hpd hae
  have := hcap p hp hpd
  omega

theorem odd_conventions_agree {n a : ℕ} {B C : ℕ → Prop}
    (hB : Greedy true n B) (hC : Greedy false n C)
    (ho : n % 2 = 1) (ha : 4 ≤ a) (han : a < n) (hc : Candidate n a) :
    B a ↔ C a := by
  have h₁ := candidate_omitted_iff hB ha han hc
  have h₂ := candidate_omitted_iff hC ha han hc
  simp only [reserve, ho, if_true] at h₁ h₂
  exact not_iff_not.mp (h₁.trans h₂.symm)

/-- Rejected candidates inject into distinct prime factors of the even reserve. -/
theorem lost_candidates_card_le {anchor : Bool} {n L : ℕ} {B : ℕ → Prop}
    (hG : Greedy anchor n B) {S : Finset ℕ}
    (hS : ∀ a ∈ S, 4 ≤ a ∧ a < n ∧ L ≤ a ∧ Candidate n a ∧ ¬ B a) :
    S.card ≤ ((n-reserve anchor n).primeFactors.filter
      (fun p => L-reserve anchor n ≤ p)).card := by
  let e := reserve anchor n
  have hfactor : ∀ a ∈ S, ∃ p, p.Prime ∧ p ∣ n-e ∧ a=e+p := by
    intro a ha
    obtain ⟨h₁,h₂,_,h₄,h₅⟩ := hS a ha
    exact (candidate_omitted_iff hG h₁ h₂ h₄).mp h₅
  refine Finset.card_le_card_of_injOn (fun a => a-e) ?_ ?_
  · intro a ha
    change a ∈ S at ha
    obtain ⟨p,hp,hd,he⟩ := hfactor a ha
    have hp' : a-e=p := by omega
    have he' : n-e ≠ 0 := by have := (hS a ha).2.1; omega
    have hL := (hS a ha).2.2.1
    change a-e ∈ (n-e).primeFactors.filter (fun p => L-e ≤ p)
    rw [hp',Finset.mem_filter]
    exact ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,he'⟩,by omega⟩
  · intro a ha b hb hab
    change a ∈ S at ha
    change b ∈ S at hb
    obtain ⟨p,_,_,hep⟩ := hfactor a ha
    obtain ⟨q,_,_,heq⟩ := hfactor b hb
    change a-e=b-e at hab
    omega

open scoped BigOperators

theorem lost_candidate_weight_le {anchor : Bool} {n L : ℕ} {B : ℕ → Prop}
    (hG : Greedy anchor n B) {S : Finset ℕ} (hL : 0 < L)
    (hS : ∀ a ∈ S, 4 ≤ a ∧ a < n ∧ L ≤ a ∧ Candidate n a ∧ ¬ B a) :
    (∑ a ∈ S, (1 : ℚ) / a) ≤
      (((n-reserve anchor n).primeFactors.filter
      (fun p => L-reserve anchor n ≤ p)).card : ℚ) / L := by
  calc
    _ ≤ ∑ _a ∈ S, (1 : ℚ) / L := by
      apply Finset.sum_le_sum
      intro a ha
      apply one_div_le_one_div_of_le
      · exact_mod_cast hL
      · exact_mod_cast (hS a ha).2.2.1
    _ = (S.card : ℚ) / L := by simp [nsmul_eq_mul, div_eq_mul_inv]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right
      · exact_mod_cast lost_candidates_card_le hG hS
      · exact_mod_cast (Nat.zero_le L)

#print axioms lost_candidate_weight_le
#print axioms odd_conventions_agree
#print axioms lost_candidates_card_le
#print axioms reserve_active_even
#print axioms reserve_unique_even
#print axioms candidate_omitted_iff
#print axioms primorial_half_rough_forced

end Erdos460.HalfRough
