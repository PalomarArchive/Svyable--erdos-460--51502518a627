import HalfRough
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

set_option warningAsError true

namespace Erdos460.HalfRough

def Quarter (n a : ℕ) : Prop :=
  ∀ p, p.Prime → p ∣ n-a → a < 4*p

def OddBlocker (anchor : Bool) (B : ℕ → Prop) (n a : ℕ) : Prop :=
  ∃ p, p.Prime ∧ p ∣ n-a ∧ 2*p ≤ a ∧ Active anchor B (a-2*p)

def ReserveBlocker (anchor : Bool) (n a : ℕ) : Prop :=
  ∃ p, p.Prime ∧ p ∣ n-reserve anchor n ∧
    (a = reserve anchor n+p ∨ a = reserve anchor n+3*p)

theorem quarter_omitted_iff {anchor : Bool} {n a : ℕ} {B : ℕ → Prop}
    (hG : Greedy anchor n B) (ha : 8 ≤ a) (han : a < n) (hc : Quarter n a) :
    ¬ B a ↔ OddBlocker anchor B n a ∨ ReserveBlocker anchor n a := by
  constructor
  · intro hf
    have hbad : ¬ ∀ b < a, Active anchor B b → Nat.Coprime (n-a) (n-b) :=
      fun h => hf ((hG a).mpr ⟨by omega,han,h⟩)
    push Not at hbad
    obtain ⟨b,hba,hb,hcopp⟩ := hbad
    obtain ⟨p,hp,hpa,hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcopp
    have hpgt := hc p hp hpa
    have he : (n-b)-(n-a)=a-b := by omega
    have hd : p ∣ a-b := by rw [← he]; exact Nat.dvd_sub hpb hpa
    obtain ⟨k,hk⟩ := hd
    have hk0 : k ≠ 0 := by intro hz; simp [hz] at hk; omega
    have hk3 : k ≤ 3 := by
      by_contra! h
      have hmul := Nat.mul_le_mul_left p (show 4 ≤ k by omega)
      omega
    have hnodd : ¬ 2 ∣ n-a := by
      intro h₂
      have := hc 2 Nat.prime_two h₂
      omega
    have hp2 : p ≠ 2 := by intro eq; exact hnodd (eq ▸ hpa)
    obtain ⟨j,hj⟩ := hp.odd_of_ne_two hp2
    have hcases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hcases with h1 | h2 | h3
    · subst k
      simp only [Nat.mul_one] at hk
      have hb₂ : 2 ∣ n-b := by omega
      have hbr := reserve_unique_even hG (by omega) hb hb₂
      rw [hbr] at hpb hk
      exact Or.inr ⟨p,hp,hpb,Or.inl (by omega)⟩
    · subst k
      have hsub : a-2*p=b := by omega
      exact Or.inl ⟨p,hp,hpa,by omega,hsub.symm ▸ hb⟩
    · subst k
      have hb₂ : 2 ∣ n-b := by omega
      have hbr := reserve_unique_even hG (by omega) hb hb₂
      rw [hbr] at hpb hk
      exact Or.inr ⟨p,hp,hpb,Or.inr (by omega)⟩
  · intro h hsel
    have hh := ((hG a).mp hsel).2.2
    rcases h with ⟨p,hp,hpa,hp2,hB⟩ | ⟨p,hp,hpr,hshape⟩
    · have he : n-(a-2*p) = (n-a)+2*p := by have := hp.pos; omega
      have hpb : p ∣ n-(a-2*p) := by
        rw [he]
        exact Nat.dvd_add hpa (dvd_mul_left _ _)
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hpa,hpb⟩)
        (hh _ (by have := hp.pos; omega) hB)
    · obtain ⟨hr,_,hrle⟩ := reserve_active_even hG (by omega)
      have he : p ∣ n-a := by
        rcases hshape with hs | hs
        · have hf : n-a=(n-reserve anchor n)-p := by omega
          rw [hf]
          exact Nat.dvd_sub hpr (dvd_refl _)
        · have hf : n-a=(n-reserve anchor n)-3*p := by omega
          rw [hf]
          exact Nat.dvd_sub hpr (dvd_mul_left _ _)
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,he,hpr⟩) (hh _ (by omega) hr)

theorem odd_blocker_before_half {anchor : Bool} {B : ℕ → Prop} {n a : ℕ}
    (hc : Quarter n a) (h : OddBlocker anchor B n a) :
    ∃ p, p.Prime ∧ p ∣ n-a ∧ 2*p ≤ a ∧
      Active anchor B (a-2*p) ∧ 2*(a-2*p) < a := by
  obtain ⟨p,hp,hd,hpa,hB⟩ := h
  have := hc p hp hd
  exact ⟨p,hp,hd,hpa,hB,by omega⟩

theorem primorial_quarter_omitted_iff {n a Y : ℕ} {B : ℕ → Prop}
    (hG : Greedy true n B) (he : n % 2 = 0) (ha : 8 ≤ a) (han : a < n)
    (hc : Quarter n a) (hcap : ∀ p, p.Prime → p ∣ n → p ≤ Y)
    (hY : 3*Y < a) :
    ¬ B a ↔ ∃ p, p.Prime ∧ p ∣ n-a ∧ 2*p ≤ a ∧ B (a-2*p) ∧ 2*(a-2*p)<a := by
  rw [quarter_omitted_iff hG ha han hc]
  have hr : reserve true n = 0 := by simp [reserve,he]
  have hnon : ¬ ReserveBlocker true n a := by
    rintro ⟨p,hp,hd,hh⟩
    simp [hr] at hd hh
    have := hcap p hp hd
    omega
  rw [or_iff_left hnon]
  constructor
  · intro h
    obtain ⟨p,hp,hd,hpa,hB,hhalf⟩ := odd_blocker_before_half hc h
    refine ⟨p,hp,hd,hpa,?_,hhalf⟩
    rcases hB with hB | ⟨_,hz⟩
    · exact hB
    · have haeq : a=2*p := by omega
      have hn : p ∣ n := by
        have hsum : n = (n-a)+2*p := by omega
        rw [hsum]
        exact Nat.dvd_add hd (dvd_mul_left _ _)
      have := hcap p hp hn
      omega
  · rintro ⟨p,hp,hd,hpa,hB,_⟩
    exact ⟨p,hp,hd,hpa,Or.inl hB⟩

/-- In the cubic-to-quadratic overlap there is at most one possible odd
blocker, even before asking whether that earlier offset was selected. -/
theorem quarter_small_prime_unique {n a p q : ℕ} (ha : 8 ≤ a)
    (han : a*a < n) (hcube : 64*n ≤ a*a*a) (hc : Quarter n a)
    (hp : p.Prime) (hq : q.Prime) (hpd : p ∣ n-a) (hqd : q ∣ n-a)
    (hp2 : 2*p ≤ a) (hq2 : 2*q ≤ a) : p = q := by
  by_contra hne
  have hcop := (Nat.coprime_primes hp hq).mpr hne
  obtain ⟨k,hk⟩ := hcop.mul_dvd_of_dvd_of_dvd hpd hqd
  have ha' : a < n := by nlinarith
  have ham : 2*a < n := by nlinarith
  have hnm : (n-a)+a=n := Nat.sub_add_cancel ha'.le
  have hprod : (2*p)*(2*q) ≤ a*a := Nat.mul_le_mul hp2 hq2
  have hkne : k ≠ 1 := by
    intro h1
    simp [h1] at hk
    nlinarith
  obtain ⟨r,hr,hrk⟩ := Nat.exists_prime_and_dvd hkne
  have hrm : r ∣ n-a := by
    rw [hk]
    exact dvd_mul_of_dvd_right hrk _
  have hbig : a*a*a < (4*p)*(4*q)*(4*r) := by
    have h₁ := hc p hp hpd
    have h₂ := hc q hq hqd
    have h₃ := hc r hr hrm
    gcongr
  have hdiv : p*q*r ∣ n-a := by
    rw [hk]
    obtain ⟨j,hj⟩ := hrk
    exact ⟨j, by simp [hj,Nat.mul_assoc]⟩
  have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt ha') hdiv
  nlinarith [Nat.sub_le n a]

#print axioms quarter_small_prime_unique
#print axioms quarter_omitted_iff
#print axioms odd_blocker_before_half
#print axioms primorial_quarter_omitted_iff
end Erdos460.HalfRough

