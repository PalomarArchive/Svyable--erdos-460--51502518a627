module

public import Mathlib.NumberTheory.Primorial
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-! The strict anchored greedy rule is reproduced verbatim from AcquisitionFixedPoint.lean. -/
namespace Erdos460.FrozenPrefix
open scoped BigOperators
def Greedy (n : Nat) (S : Nat → Prop) : Prop :=
  ∀ d, S d ↔ d < n ∧ ∀ a, a < d → S a → Nat.Coprime (n-d) (n-a)


theorem greedy_zero {n : Nat} {S : Nat → Prop} (h : Greedy n S) (hn : 0 < n) :
    S 0 := (h 0).mpr ⟨hn, fun a ha => by omega⟩

theorem greedy_pairwise {n : Nat} {S : Nat → Prop} (h : Greedy n S)
    {a b : Nat} (ha : S a) (hb : S b) (hne : a ≠ b) :
    Nat.Coprime (n-a) (n-b) := by
  by_cases hab : a < b
  · exact ((h b).mp hb).2 a hab ha |>.symm
  · exact ((h a).mp ha).2 b (by omega) hb


end Erdos460.FrozenPrefix
namespace Erdos460.FrozenPrefix
open scoped BigOperators

theorem frozen_prefix_iff {n D : ℕ} {S : ℕ → Prop}
    (g : Greedy n S) (hD : 2 ≤ D) (hn : D+1 < n) :
    (∀ a ≤ D+1, S a ↔ a ≤ 2) ↔
    ∀ p ≤ D, Nat.Prime p → p ∣ n-1 := by
  classical
  constructor
  · intro pre p hpD hp
    have base : 2 ∣ n - 1 := by
      by_contra k
      have c := greedy_pairwise g ((pre 0 (by omega)).mpr (by decide))
        ((pre 2 (by omega)).mpr (by decide)) (by decide)
      have hn₂ : 2 ∣ n := by
        rw [Nat.dvd_iff_mod_eq_zero] at k ⊢
        omega
      have hn₂' : 2 ∣ n-2 := Nat.dvd_sub hn₂ (by decide)
      exact Nat.not_coprime_of_dvd_of_dvd (by decide) (by simpa using hn₂) hn₂' c
    induction p using Nat.strongRecOn with
    | ind p ih =>
      by_cases h2 : p = 2
      · simpa [h2] using base
      have hodd := hp.eq_two_or_odd.resolve_left h2
      have hp2 := hp.two_le
      by_contra miss
      have reject : ¬S (p+1) := fun hs => by
        have := (pre (p+1) (by omega)).mp hs
        have := hp.two_le
        omega
      apply reject
      refine (g _).mpr ⟨by omega, ?_⟩
      intro a ha hs
      have a2 := (pre a (by omega)).mp hs
      by_contra bad
      obtain ⟨r,hr,hra,hrb⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
      have hgap : r ∣ p+1-a := by
        convert Nat.dvd_sub hrb hra using 1; omega
      have rle : r ≤ p := by
        have rr := Nat.le_of_dvd (by omega : 0 < p+1-a) hgap
        by_contra! x
        have rEq : r = p+1 := by omega
        rw [rEq] at hr
        rcases hr.eq_two_or_odd with e | e <;> omega
      have hrp : r ≠ p := by
        intro eq
        subst r
        exact miss (by
          have he : n-1 = (n-(p+1))+p := by omega
          rw [he]
          exact Nat.dvd_add hra (dvd_refl p))
      have hd := ih r (by omega) (by omega) hr
      have hh : r ∣ p := by
        convert Nat.dvd_sub hd hra using 1; omega
      exact hrp ((hp.eq_one_or_self_of_dvd r hh).resolve_left hr.ne_one)
  · intro all a ha
    have two : 2 ∣ n-1 := all 2 hD Nat.prime_two
    constructor
    · intro h
      by_contra! gt
      obtain ⟨p,hp,hpa⟩ := Nat.exists_prime_and_dvd (by omega : a-1 ≠ 1)
      have hpD := (Nat.le_of_dvd (by omega : 0<a-1) hpa).trans (by omega : a-1≤D)
      have hd := all p hpD hp
      have hnA : p ∣ n-a := by convert Nat.dvd_sub hd hpa using 1; omega
      have one : S 1 := by
        refine (g 1).mpr ⟨by omega, ?_⟩
        intro k hk _
        have e : k=0 := by omega
        subst k
        by_contra bad
        obtain ⟨r,hr,hr₁,hr₂⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
        exact hr.not_dvd_one (by convert Nat.dvd_sub hr₂ hr₁ using 1; omega)
      exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hnA hd
        (greedy_pairwise g h one (by omega))
    · intro h
      interval_cases a
      · exact greedy_zero g (by omega)
      · refine (g 1).mpr ⟨by omega, ?_⟩
        intro k hk _
        have e : k=0 := by omega
        subst k
        by_contra bad
        obtain ⟨r,hr,hr₁,hr₂⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
        exact hr.not_dvd_one (by convert Nat.dvd_sub hr₂ hr₁ using 1; omega)
      · refine (g 2).mpr ⟨by omega, ?_⟩
        intro k hk _
        by_contra bad
        obtain ⟨r,hr,hr₁,hr₂⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
        have hgap : r ∣ 2-k := by convert Nat.dvd_sub hr₂ hr₁ using 1; omega
        have hr2 : r = 2 := by
          have := Nat.le_of_dvd (by omega : 0<2-k) hgap
          have := hr.two_le
          omega
        subst r
        rw [Nat.dvd_iff_mod_eq_zero] at two hr₁
        omega

theorem primorial_dvd_iff {D m : ℕ} :
    (∀ p ≤ D, Nat.Prime p → p ∣ m) ↔ primorial D ∣ m := by
  let F := (Finset.range (D+1)).filter Nat.Prime
  have memF (p : ℕ) : p ∈ F ↔ p ≤ D ∧ Nat.Prime p := by
    simp only [F, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  change _ ↔ (∏ p ∈ F, p) ∣ m
  constructor
  · intro h
    have lift (A : Finset ℕ) (hA : A ⊆ F) : (∏ p ∈ A, p) ∣ m := by
      classical
      induction A using Finset.induction_on with
      | empty => simp
      | insert p A pA ih =>
        have hp := (memF p).mp (hA (Finset.mem_insert_self _ _))
        have hAF : A ⊆ F := fun _ x => hA (Finset.mem_insert_of_mem x)
        rw [Finset.prod_insert pA]
        apply Nat.Coprime.mul_dvd_of_dvd_of_dvd _ (h p hp.1 hp.2) (ih hAF)
        apply Nat.coprime_prod_right_iff.mpr
        intro q hq
        apply hp.2.coprime_iff_not_dvd.mpr
        intro hd
        have hqP := ((memF q).mp (hAF hq)).2
        have eq := (hqP.eq_one_or_self_of_dvd p hd).resolve_left hp.2.ne_one
        exact pA (eq ▸ hq)
    exact lift F (fun _ hF => hF)
  · intro h p hp hpP
    exact (Finset.dvd_prod_of_mem id ((memF p).mpr ⟨hp,hpP⟩)).trans h

theorem frozen_prefix_iff_primorial {n D : ℕ} {S : ℕ → Prop}
    (g : Greedy n S) (hD : 2 ≤ D) (hn : D+1 < n) :
    (∀ a ≤ D+1, S a ↔ a ≤ 2) ↔ primorial D ∣ n-1 :=
  (frozen_prefix_iff g hD hn).trans primorial_dvd_iff

theorem even_frozen_prefix_iff {n D : ℕ} {S : ℕ → Prop}
    (g : Greedy n S) (hn : D < n) :
    (∀ a ≤ D, S a ↔ a ≤ 1) ↔ ∀ p ≤ D, Nat.Prime p → p ∣ n := by
  classical
  constructor
  · intro pre p hpD hp
    induction p using Nat.strongRecOn with
    | ind p ih =>
      by_contra miss
      have hp2 := hp.two_le
      have reject : ¬S p := fun hs => by have := (pre p hpD).mp hs; omega
      apply reject
      refine (g _).mpr ⟨by omega, ?_⟩
      intro a ha hs
      by_contra bad
      obtain ⟨r,hr,hr₁,hr₂⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
      have hgap : r ∣ p-a := by convert Nat.dvd_sub hr₂ hr₁ using 1; omega
      have rle := Nat.le_of_dvd (by omega : 0 < p-a) hgap
      have hrp : r ≠ p := by
        intro e
        subst r
        apply miss
        have h := Nat.dvd_add hr₁ (dvd_refl p)
        rwa [show n-p+p=n by omega] at h
      have hrd := ih r (by omega) (by omega) hr
      have hd : r ∣ p := by convert Nat.dvd_sub hrd hr₁ using 1; omega
      exact hrp ((hp.eq_one_or_self_of_dvd r hd).resolve_left hr.ne_one)
  · intro all a ha
    constructor
    · intro h
      by_contra! gt
      obtain ⟨p,hp,hpa⟩ := Nat.exists_prime_and_dvd (by omega : a ≠ 1)
      have hpD := (Nat.le_of_dvd (by omega : 0<a) hpa).trans ha
      have hd := all p hpD hp
      have hnA := Nat.dvd_sub hd hpa
      have zer : S 0 := greedy_zero g (by omega)
      exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hnA (by simpa using hd)
        (greedy_pairwise g h zer (by omega))
    · intro h
      interval_cases a
      · exact greedy_zero g (by omega)
      · refine (g 1).mpr ⟨by omega, ?_⟩
        intro k hk _
        have e : k=0 := by omega
        subst k
        by_contra bad
        obtain ⟨r,hr,hr₁,hr₂⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
        exact hr.not_dvd_one (by convert Nat.dvd_sub hr₂ hr₁ using 1; omega)

theorem parity_frozen_prefix_iff {n D : ℕ} {S : ℕ → Prop}
    (g : Greedy n S) (hD : 2 ≤ D) (hn : D + n % 2 < n) :
    (∀ a ≤ D + n % 2, S a ↔ a ≤ 1 + n % 2) ↔
      primorial D ∣ n - n % 2 := by
  by_cases e : n % 2 = 0
  · simp only [e, Nat.add_zero, Nat.sub_zero] at hn ⊢
    exact (even_frozen_prefix_iff g hn).trans primorial_dvd_iff
  · have e' : n % 2 = 1 := by omega
    simpa only [e'] using frozen_prefix_iff_primorial g hD (by omega : D+1<n)

#print axioms parity_frozen_prefix_iff
#print axioms even_frozen_prefix_iff

#print axioms frozen_prefix_iff
#print axioms frozen_prefix_iff_primorial
end Erdos460.FrozenPrefix

namespace Erdos460.FrozenPrefix

/-- In the interior of a frozen odd prefix the entire owner graph is a star. -/
theorem frozen_unique_owner {n D d b : ℕ} {S : ℕ → Prop}
    (g : Greedy n S) (hD : 2 ≤ D) (hn : D + 1 < n)
    (all : ∀ p ≤ D, Nat.Prime p → p ∣ n - 1)
    (hd : 3 ≤ d) (hdD : d ≤ D) :
    (b < d ∧ S b ∧ ¬ Nat.Coprime (n-d) (n-b)) ↔ b = 1 := by
  have pre := (frozen_prefix_iff g hD hn).mpr all
  constructor
  · rintro ⟨hbd, hs, bad⟩
    have hb := (pre b (by omega)).mp hs
    obtain ⟨p, hp, hpd, hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    have hgap : p ∣ d-b := by
      convert Nat.dvd_sub hpb hpd using 1
      omega
    have hpD := (Nat.le_of_dvd (by omega : 0 < d-b) hgap).trans (by omega : d-b ≤ D)
    have a := all p hpD hp
    by_contra hb1
    have h : n-b = n-1+1 ∨ n-1 = n-b+1 := by omega
    rcases h with e | e
    · apply hp.not_dvd_one
      convert Nat.dvd_sub hpb a using 1
      omega
    · apply hp.not_dvd_one
      convert Nat.dvd_sub a hpb using 1
      omega
  · rintro rfl
    refine ⟨by omega, (pre 1 (by omega)).mpr (by decide), ?_⟩
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : d-1 ≠ 1)
    have hpD := (Nat.le_of_dvd (by omega : 0 < d-1) hpd).trans (by omega : d-1 ≤ D)
    have a := all p hpD hp
    have hq : p ∣ n-d := by
      convert Nat.dvd_sub a hpd using 1
      omega
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hq a

end Erdos460.FrozenPrefix

#print axioms Erdos460.FrozenPrefix.frozen_unique_owner


namespace Erdos460.FrozenPrefix

/-- Small prime factors of a rejected mark are exactly those of its shifted offset. -/
theorem frozen_prime_factor {n D d p : ℕ}
    (hn : D + 1 < n) (hd : 1 ≤ d) (hdD : d ≤ D)
    (all : ∀ r ≤ D, Nat.Prime r → r ∣ n - 1)
    (hp : Nat.Prime p) (hpD : p ≤ D) :
    p ∣ n-d ↔ p ∣ d-1 := by
  have a := all p hpD hp
  constructor <;> intro h
  · convert Nat.dvd_sub a h using 1
    omega
  · convert Nat.dvd_sub a h using 1
    omega

end Erdos460.FrozenPrefix

#print axioms Erdos460.FrozenPrefix.frozen_prime_factor
