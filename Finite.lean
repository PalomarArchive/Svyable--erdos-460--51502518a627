/-
Copyright 2026 Sven Hardy Benson
SPDX-License-Identifier: MIT
-/
module
public import Mathlib

@[expose] public section

/-! Erdős 460: proper-only truncated reciprocal sums.
The finite translated greedy rule covers both conventions described in
the problem discussion. This is not a solution of the full truncated question. -/


open scoped BigOperators
open Filter
namespace Erdos460

/-- A number has no prime factor at most the cutoff (1 is always rough). -/
def Rough (m y : ℕ) : Prop :=
  m = 1 ∨ ∀ p : ℕ, p.Prime → p ∣ m → y < p

/-- Translated integers m=n-a corresponding to the forced rough offsets. -/
noncomputable def roughSet (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico 1 n).filter fun m ↦ Rough m (n - m)

/-- Pairwise coprime translated integers in [1,n). -/
def Admissible (n : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.Ico 1 n ∧ (A : Set ℕ).Pairwise Nat.Coprime

/-- Exact finite greedy rule in translated coordinates. Larger m means
an earlier offset. With includeZero=true the initial translated integer
n is also required to be coprime to each selected m. -/
def Greedy (includeZero : Bool) (n : ℕ) (A : Finset ℕ) : Prop :=
  Admissible n A ∧
  (∀ m ∈ A, includeZero = true → Nat.Coprime m n) ∧
  ∀ m ∈ Finset.Ico 1 n, (includeZero = true → Nat.Coprime m n) →
    (∀ b ∈ A, m < b → Nat.Coprime m b) → m ∈ A

/-- Shifted reciprocal weight of the translated set. -/
noncomputable def weight (n : ℕ) (A : Finset ℕ) : ℝ :=
  ∑ m ∈ A, 1 / ((n - m : ℕ) : ℝ)

/-- The proper-only sum: the selected offsets with a prime divisor of
their translate no larger than the offset. -/
noncomputable def properWeight (n : ℕ) (A : Finset ℕ) : ℝ :=
  weight n (A \ roughSet n)


private theorem exists_greedyOn (k : ℕ) :
    ∀ U : Finset ℕ, (∀ x ∈ U, x < k) →
      ∃ A : Finset ℕ, A ⊆ U ∧ (A : Set ℕ).Pairwise Nat.Coprime ∧
        ∀ x ∈ U, (∀ y ∈ A, x < y → Nat.Coprime x y) → x ∈ A := by
  classical
  induction k with
  | zero =>
    intro U hU
    refine ⟨∅, by simp, ?_, ?_⟩
    · simp
    · intro x hx _
      exact (Nat.not_lt_zero x (hU x hx)).elim
  | succ k ih =>
    intro U hU
    by_cases hk : k ∈ U
    · let V := U.filter (fun x ↦ x < k ∧ Nat.Coprime x k)
      have hv : ∀ x ∈ V, x < k := by
        intro x hx
        exact (Finset.mem_filter.mp hx).2.1
      obtain ⟨A, hAs, hAp, hAg⟩ := ih V hv
      have hAU : A ⊆ U := fun x hx ↦ (Finset.mem_filter.mp (hAs hx)).1
      have hAc : ∀ x ∈ A, Nat.Coprime x k := fun x hx ↦
        (Finset.mem_filter.mp (hAs hx)).2.2
      refine ⟨insert k A, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hk
        · exact hAU hx
      · intro x hx y hy hxy
        change x ∈ insert k A at hx
        change y ∈ insert k A at hy
        rcases Finset.mem_insert.mp hx with hxe | hxA
        · rcases Finset.mem_insert.mp hy with hye | hyA
          · exact (hxy (hxe.trans hye.symm)).elim
          · rw [hxe]
            exact (hAc y hyA).symm
        · rcases Finset.mem_insert.mp hy with hye | hyA
          · rw [hye]
            exact hAc x hxA
          · exact hAp hxA hyA hxy
      · intro x hx hcop
        by_cases heq : x = k
        · simp [heq]
        have hxk : x < k := by have := hU x hx; omega
        have hxc : Nat.Coprime x k :=
          hcop k (Finset.mem_insert_self _ _) hxk
        have hxV : x ∈ V := Finset.mem_filter.mpr ⟨hx, hxk, hxc⟩
        exact Finset.mem_insert_of_mem
          (hAg x hxV (fun y hy hxy ↦ hcop y (Finset.mem_insert_of_mem hy) hxy))
    · apply ih U
      intro x hx
      have h := hU x hx
      have hne : x ≠ k := fun he ↦ hk (he ▸ hx)
      omega

/-- A finite greedy set exists for every input and both initial conventions. -/
theorem greedy_exists (b : Bool) (n : ℕ) : ∃ A : Finset ℕ, Greedy b n A := by
  classical
  let U := (Finset.Ico 1 n).filter (fun m ↦ b = true → Nat.Coprime m n)
  have hU : ∀ x ∈ U, x < n := by
    intro x hx
    exact (Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1).2
  obtain ⟨A, hAs, hAp, hAg⟩ := exists_greedyOn n U hU
  refine ⟨A, ⟨?_, hAp⟩, ?_, ?_⟩
  · intro x hx
    exact (Finset.mem_filter.mp (hAs hx)).1
  · intro x hx
    exact (Finset.mem_filter.mp (hAs hx)).2
  · intro x hx hzero hcop
    exact hAg x (Finset.mem_filter.mpr ⟨hx, hzero⟩) hcop


private theorem rough_coprime_later {n m b : ℕ} (hm : Rough m (n-m))
    (hmb : m < b) (hbn : b ≤ n) : Nat.Coprime m b := by
  by_contra hc
  obtain ⟨p, hp, hpm, hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have hgap : p ∣ b - m := Nat.dvd_sub hpb hpm
  have hle : p ≤ b - m := Nat.le_of_dvd (Nat.sub_pos_of_lt hmb) hgap
  have hle' : p ≤ n - m := by omega
  rcases hm with hOne | hDiv
  · subst m
    exact hp.not_dvd_one hpm
  · exact (not_lt_of_ge hle') (hDiv p hp hpm)

theorem rough_forced {b : Bool} {n : ℕ} {A : Finset ℕ}
    (h : Greedy b n A) : roughSet n ⊆ A := by
  classical
  intro m hm
  have hm' : m ∈ Finset.Ico 1 n ∧ Rough m (n - m) := by
    simpa only [roughSet, Finset.mem_filter] using hm
  have hmn : m < n := (Finset.mem_Ico.mp hm'.1).2
  apply h.2.2 m hm'.1
  · intro _
    exact rough_coprime_later hm'.2 hmn le_rfl
  · intro a ha hma
    exact rough_coprime_later hm'.2 hma
      (Finset.mem_Ico.mp (h.1.1 ha)).2.le



/-- In the zero-included convention, any prime dividing n is absent
from every selected positive translate. -/
theorem selected_avoids_prime_of_dvd_n {n m p : ℕ} {A : Finset ℕ}
    (hG : Greedy true n A) (hm : m ∈ A) (hp : p.Prime) (hn : p ∣ n) :
    ¬ p ∣ m := by
  intro hpm
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpm, hn⟩)
    (hG.2.1 m hm rfl)

/-- In the no-zero convention, the residue -1 modulo the small primes
reserves each small prime for a forced rough translate. -/
theorem proper_avoids_prime_of_dvd_succ {n y m p : ℕ} {A : Finset ℕ}
    (hG : Greedy false n A) (hn : y < n)
    (hdiv : ∀ q : ℕ, q.Prime → q ≤ y → q ∣ n+1)
    (hm : m ∈ A \ roughSet n) (hp : p.Prime) (hpy : p ≤ y) :
    ¬ p ∣ m := by
  classical
  let t := n+1-p
  have hp2 := hp.two_le
  have ht : t ∈ Finset.Ico 1 n := by
    apply Finset.mem_Ico.mpr
    dsimp [t]
    omega
  have htd : n-t = p-1 := by
    dsimp [t]
    omega
  have hpt : p ∣ t := Nat.dvd_sub (hdiv p hp hpy) (dvd_refl p)
  have htr : Rough t (n-t) := by
    right
    intro q hq hqt
    rw [htd]
    by_contra hbad
    have hqy : q ≤ y := by omega
    have hqp := Nat.dvd_sub (hdiv q hq hqy) hqt
    have heq : n+1-t=p := by
      dsimp [t]
      omega
    rw [heq] at hqp
    have hqeq := (hp.dvd_iff_eq hq.ne_one).mp hqp
    omega
  have htR : t ∈ roughSet n := Finset.mem_filter.mpr ⟨ht,htr⟩
  have htA := rough_forced hG htR
  have hmA := (Finset.mem_sdiff.mp hm).1
  have hmt : m ≠ t := by
    intro he
    exact (Finset.mem_sdiff.mp hm).2 (by simpa [he] using htR)
  intro hpm
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hpm,hpt⟩)
    (hG.1.2 hmA htA hmt)


/-- The small-prime divisibility pattern survives translation of n by
a multiple of every prime through D. -/
theorem prime_pattern_add {n D Q : ℕ} (hn : D < n)
    (hQ : ∀ p : ℕ, p.Prime → p ≤ D → p ∣ Q) :
    ∀ p d : ℕ, p.Prime → p ≤ D → d ≤ D →
      (p ∣ n-d ↔ p ∣ (n+Q)-d) := by
  intro p d hp hpD hd
  have he : n+Q-d = (n-d)+Q := by omega
  rw [he]
  exact ⟨fun h ↦ Nat.dvd_add h (hQ p hp hpD), fun h ↦ by
    have h' := Nat.dvd_sub h (hQ p hp hpD)
    simpa using h'⟩

/-- All compatibility tests involving offsets at most D are determined
by the divisibility pattern of primes at most D. Offset zero is allowed. -/
theorem coprime_offsets_of_pattern {n n' D d e : ℕ}
    (hn : D < n) (hn' : D < n') (hed : e < d) (hd : d ≤ D)
    (hpat : ∀ p t : ℕ, p.Prime → p ≤ D → t ≤ D →
      (p ∣ n-t ↔ p ∣ n'-t)) :
    Nat.Coprime (n-d) (n-e) ↔ Nat.Coprime (n'-d) (n'-e) := by
  have aux : ∀ a b : ℕ, D < b →
      (∀ p t : ℕ, p.Prime → p ≤ D → t ≤ D → (p ∣ b-t → p ∣ a-t)) →
      Nat.Coprime (a-d) (a-e) → Nat.Coprime (b-d) (b-e) := by
    intro a b hb hba hcop
    by_contra hc
    obtain ⟨p,hp,hpd,hpe⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hgap := Nat.dvd_sub hpe hpd
    have heq : b-e-(b-d) = d-e := by omega
    rw [heq] at hgap
    have hpD : p ≤ D := (Nat.le_of_dvd (Nat.sub_pos_of_lt hed) hgap).trans (by omega)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p,hp,hba p d hp hpD hd hpd,hba p e hp hpD (by omega) hpe⟩) hcop
  exact ⟨aux n n' hn' (fun p t hp hpd ht ↦ (hpat p t hp hpd ht).mpr),
    aux n' n hn (fun p t hp hpd ht ↦ (hpat p t hp hpd ht).mp)⟩

/-- Finite greedy membership through D depends only on the small-prime
pattern, simultaneously for both initial conventions. -/
theorem greedy_offsets_of_pattern {b : Bool} {n n' D : ℕ} {A A' : Finset ℕ}
    (hn : D < n) (hn' : D < n')
    (hG : Greedy b n A) (hG' : Greedy b n' A')
    (hpat : ∀ p t : ℕ, p.Prime → p ≤ D → t ≤ D →
      (p ∣ n-t ↔ p ∣ n'-t)) :
    ∀ d : ℕ, 0 < d → d ≤ D → (n-d ∈ A ↔ n'-d ∈ A') := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd hdD
    have step : ∀ a a' : ℕ, D < a → D < a' →
        ∀ S S' : Finset ℕ, Greedy b a S → Greedy b a' S' →
        (∀ p t : ℕ, p.Prime → p ≤ D → t ≤ D → (p ∣ a-t ↔ p ∣ a'-t)) →
        (∀ e : ℕ, e < d → 0 < e → e ≤ D → (a-e ∈ S ↔ a'-e ∈ S')) →
        a-d ∈ S → a'-d ∈ S' := by
      intro a a' ha ha' S S' hS hS' hP hI hmem
      have hmem' : a'-d ∈ Finset.Ico 1 a' := Finset.mem_Ico.mpr (by omega)
      apply hS'.2.2 (a'-d) hmem'
      · intro hb
        have hcop := hS.2.1 (a-d) hmem hb
        have h := (coprime_offsets_of_pattern ha ha' hd hdD hP).mp
        simpa using h (by simpa using hcop)
      · intro t ht hdt
        have ht' := Finset.mem_Ico.mp (hS'.1.1 ht)
        let e := a'-t
        have he : 0 < e := by dsimp [e]; omega
        have hed : e < d := by dsimp [e]; omega
        have heD : e ≤ D := by omega
        have heq : a'-e = t := by dsimp [e]; omega
        have hS'e : a'-e ∈ S' := by simpa only [heq] using ht
        have hSe := (hI e hed he heD).mpr hS'e
        have hne : a-d ≠ a-e := by omega
        have hcop := hS.1.2 hmem hSe hne
        have hcop' := (coprime_offsets_of_pattern ha ha' hed hdD hP).mp hcop
        simpa only [heq] using hcop'
    exact ⟨step n n' hn hn' A A' hG hG' hpat ih,
      step n' n hn' hn A' A hG' hG
        (fun p t hp hpD ht ↦ (hpat p t hp hpD ht).symm)
        (fun e he he0 heD ↦ (ih e he he0 heD).symm)⟩

/-- The finite greedy rule determines the translated set uniquely,
including for empty intervals and either initial-zero convention. -/
theorem greedy_unique {b : Bool} {n : ℕ} {A B : Finset ℕ}
    (hA : Greedy b n A) (hB : Greedy b n B) : A = B := by
  have forward : ∀ S T : Finset ℕ, Greedy b n S → Greedy b n T → S ⊆ T := by
    intro S T hS hT m hm
    have hi := Finset.mem_Ico.mp (hS.1.1 hm)
    have hD : n - 1 < n := by omega
    have hd : 0 < n - m := by omega
    have hdD : n - m ≤ n - 1 := by omega
    have heq : n - (n - m) = m := by omega
    have hpat : ∀ p t : ℕ, p.Prime → p ≤ n - 1 → t ≤ n - 1 →
        (p ∣ n-t ↔ p ∣ n-t) := by
      intros
      exact Iff.rfl
    have h := greedy_offsets_of_pattern hD hD hS hT hpat (n-m) hd hdD
    rw [heq] at h
    exact h.mp hm
  exact Finset.Subset.antisymm (forward A B hA hB) (forward B A hB hA)

/-- The finite greedy rule has exactly one solution for every input. -/
theorem greedy_exists_unique (b : Bool) (n : ℕ) :
    ∃! A : Finset ℕ, Greedy b n A := by
  obtain ⟨A, hA⟩ := greedy_exists b n
  exact ⟨A, hA, fun B hB => greedy_unique hB hA⟩

/-- Exact acceptance criterion: admissibility supplies the reverse
implication missing from the maximality clause of the definition. -/
theorem greedy_mem_iff {b : Bool} {n m : ℕ} {A : Finset ℕ}
    (hG : Greedy b n A) :
    m ∈ A ↔ m ∈ Finset.Ico 1 n ∧
      (b = true → Nat.Coprime m n) ∧
      (∀ t ∈ A, m < t → Nat.Coprime m t) := by
  constructor
  · intro hm
    refine ⟨hG.1.1 hm, hG.2.1 m hm, ?_⟩
    intro t ht hmt
    exact hG.1.2 hm ht (ne_of_lt hmt)
  · rintro ⟨hm, hzero, hearlier⟩
    exact hG.2.2 m hm hzero hearlier

/-- The selected proper offsets through D are periodic under translation
by any common multiple of the primes through D. -/
theorem proper_offsets_periodic {b : Bool} {n D Q : ℕ} {A A' : Finset ℕ}
    (hn : D < n) (hQ : ∀ p : ℕ, p.Prime → p ≤ D → p ∣ Q)
    (hG : Greedy b n A) (hG' : Greedy b (n+Q) A') :
    ∀ d : ℕ, 0 < d → d ≤ D →
      (n-d ∈ A \ roughSet n ↔ n+Q-d ∈ A' \ roughSet (n+Q)) := by
  classical
  intro d hd hdD
  have hn' : D < n+Q := by omega
  have hpat := prime_pattern_add hn hQ
  have hmem := greedy_offsets_of_pattern hn hn' hG hG' hpat d hd hdD
  have hR : ∀ m : ℕ, Rough m d ↔ ∀ p : ℕ, p.Prime → p ∣ m → d < p := by
    intro m
    constructor
    · rintro (rfl | h)
      · intro p hp hp1
        exact (hp.not_dvd_one hp1).elim
      · exact h
    · exact Or.inr
  have hr : Rough (n-d) d ↔ Rough (n+Q-d) d := by
    simp only [hR]
    constructor
    · intro h p hp hp'
      by_contra hc
      have hpD : p ≤ D := by omega
      exact hc (h p hp ((hpat p d hp hpD hdD).mpr hp'))
    · intro h p hp hp'
      by_contra hc
      have hpD : p ≤ D := by omega
      exact hc (h p hp ((hpat p d hp hpD hdD).mp hp'))
  have hm : n-d ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr (by omega)
  have hm' : n+Q-d ∈ Finset.Ico 1 (n+Q) := Finset.mem_Ico.mpr (by omega)
  have hd1 : n-(n-d)=d := by omega
  have hd2 : n+Q-(n+Q-d)=d := by omega
  simp only [Finset.mem_sdiff, roughSet, Finset.mem_filter, hm, hm', true_and, hd1, hd2]
  exact and_congr hmem (not_congr hr)



/-- A prime is reserved if it is used by the initial zero offset or
by some rough positive translate. The latter is forced in any greedy set. -/
def ReservedPrime (b : Bool) (n p : ℕ) : Prop :=
  (b = true ∧ p ∣ n) ∨ ∃ t ∈ roughSet n, p ∣ t

/-- Reservation is determined by the residue modulo p and the small
prime pattern through that residue. -/
theorem reservedPrime_iff {b : Bool} {n p : ℕ} (hp : p.Prime)
    (hpn : p < n) :
    ReservedPrime b n p ↔
      (b = true ∧ p ∣ n) ∨
        (0 < n % p ∧ Rough (n - n % p) (n % p)) := by
  classical
  have hrp := Nat.mod_lt n hp.pos
  have hrn : n % p < n := hrp.trans hpn
  unfold ReservedPrime
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨t, ht, hpt⟩
    have ht' := Finset.mem_filter.mp ht
    have hti := Finset.mem_Ico.mp ht'.1
    have hdpos : 0 < n-t := by omega
    have hdlt : n-t < p := by
      rcases ht'.2 with he | h
      · rw [he] at hpt
        exact (hp.not_dvd_one hpt).elim
      · exact h p hp hpt
    have hmod : n % p = n-t := by
      calc
        n % p = (t+(n-t)) % p := by
          congr 1
          omega
        _ = n-t := by
          rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hpt, zero_add,
            Nat.mod_eq_of_lt hdlt, Nat.mod_eq_of_lt hdlt]
    refine ⟨by omega, ?_⟩
    have hsub : n - n % p = t := by omega
    rw [hsub, hmod]
    exact ht'.2
  · rintro ⟨hr, hrough⟩
    let t := n-n%p
    have htd : n-t = n%p := by dsimp [t]; omega
    have ht : t ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr (by dsimp [t]; omega)
    have hpt : p ∣ t := by
      dsimp [t]
      have he : n - n % p = p * (n / p) := by
        have h := Nat.mod_add_div n p
        omega
      rw [he]
      exact dvd_mul_right _ _
    refine ⟨t, Finset.mem_filter.mpr ⟨ht, ?_⟩, hpt⟩
    rw [htd]
    exact hrough

/-- If a nonreserved prime is the only prime divisor of a translated
integer below its positive offset, there is a selected proper offset
no later than this witness. No probability or sieve hypothesis is used. -/
theorem nonreserved_witness_forces_proper {b : Bool} {n p m : ℕ}
    {A : Finset ℕ} (hG : Greedy b n A)
    (hm : m ∈ Finset.Ico 1 n)
    (hp : p.Prime) (hpm : p ∣ m) (hpd : p ≤ n-m)
    (hnot : ¬ ReservedPrime b n p)
    (honly : ∀ q : ℕ, q.Prime → q ∣ m → q ≤ n-m → q = p) :
    ∃ t ∈ A \ roughSet n, m ≤ t := by
  classical
  by_contra hno
  have hroughEarlier : ∀ t ∈ A, m ≤ t → t ∈ roughSet n := by
    intro t ht hmt
    by_contra htr
    exact hno ⟨t, Finset.mem_sdiff.mpr ⟨ht,htr⟩, hmt⟩
  have hm' := Finset.mem_Ico.mp hm
  have hmA : m ∈ A := by
    apply hG.2.2 m hm
    · intro hb
      by_contra hc
      obtain ⟨q,hq,hqm,hqn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
      have hgap := Nat.dvd_sub hqn hqm
      have hql := Nat.le_of_dvd (Nat.sub_pos_of_lt hm'.2) hgap
      have hqp := honly q hq hqm hql
      subst q
      exact hnot (Or.inl ⟨hb,hqn⟩)
    · intro t ht hmt
      by_contra hc
      obtain ⟨q,hq,hqm,hqt⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
      have hgap := Nat.dvd_sub hqt hqm
      have hql := Nat.le_of_dvd (Nat.sub_pos_of_lt hmt) hgap
      have htn := (Finset.mem_Ico.mp (hG.1.1 ht)).2
      have hqp := honly q hq hqm (by omega)
      subst q
      exact hnot (Or.inr ⟨t,hroughEarlier t ht hmt.le,hqt⟩)
  have hmR := hroughEarlier m hmA le_rfl
  exact hnot (Or.inr ⟨m,hmR,hpm⟩)


/-- Every prime below n is used by a selected translate unless it is
already used by the initial zero offset. -/
theorem prime_used {b : Bool} {n p : ℕ} {A : Finset ℕ}
    (hG : Greedy b n A) (hp : p.Prime) (hpn : p < n)
    (hinit : b = true → ¬ p ∣ n) :
    ∃ m ∈ A, p ∣ m := by
  classical
  by_contra hn
  have hmem : p ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨hp.one_le, hpn⟩
  have hA : p ∈ A := by
    apply hG.2.2 p hmem
    · intro hb
      by_contra hc
      obtain ⟨q,hq,hqp,hqn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
      have he := (hp.dvd_iff_eq hq.ne_one).mp hqp
      exact hinit hb (by simpa only [he] using hqn)
    · intro m hm _
      by_contra hc
      obtain ⟨q,hq,hqp,hqm⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
      have he := (hp.dvd_iff_eq hq.ne_one).mp hqp
      exact hn ⟨m,hm,by simpa only [he] using hqm⟩
  exact hn ⟨p,hA,dvd_rfl⟩

private theorem only_two_multiples {p t : ℕ} (hp : 0 < p)
    (ht : 0 < t) (hsmall : t < 3*p) (hdiv : p ∣ t) :
    t = p ∨ t = 2*p := by
  obtain ⟨k,hk⟩ := hdiv
  have hk0 : k ≠ 0 := by
    intro he
    simp [he] at hk
    omega
  have hk3 : k < 3 := by
    by_contra he
    have hle : p*3 ≤ p*k := Nat.mul_le_mul_left p (by omega)
    omega
  have hcases : k = 1 ∨ k = 2 := by omega
  rcases hcases with h | h <;> simp [hk,h,mul_comm]

/-- Every prime strictly between n/3 and (n-2)/2 is used by a proper
translate. The prime is not used by the initial offset, in either
convention, and neither of its two possible multiples is rough. -/
theorem prime_interval_forces_proper {b : Bool} {n p : ℕ} {A : Finset ℕ}
    (hG : Greedy b n A) (hp : p.Prime)
    (hlo : 2*p+2 ≤ n) (hhi : n < 3*p) :
    ∃ m ∈ A \ roughSet n, p ∣ m := by
  classical
  have hpn : p < n := by omega
  have hn : ¬ p ∣ n := by
    intro hd
    rcases only_two_multiples hp.pos (by omega : 0 < n) hhi hd with h | h <;> omega
  obtain ⟨m,hm,hpm⟩ := prime_used hG hp hpn (fun _ ↦ hn)
  have hmi := Finset.mem_Ico.mp (hG.1.1 hm)
  refine ⟨m,Finset.mem_sdiff.mpr ⟨hm,?_⟩,hpm⟩
  intro hr
  have hr' := (Finset.mem_filter.mp hr).2
  rcases only_two_multiples hp.pos (by omega : 0 < m) (by omega : m < 3*p) hpm with h | h
  · have hp2 := hp.two_le
    rcases hr' with he | hh
    · omega
    · have hbad := hh p hp hpm
      omega
  · have hp2 := hp.two_le
    rcases hr' with he | hh
    · omega
    · have hd2 : 2 ∣ m := by rw [h]; exact dvd_mul_right _ _
      have hbad := hh 2 Nat.prime_two hd2
      omega

/-- A prime in the indicated interval certifies strictly positive
proper weight, quantitatively at least 1/n. -/
theorem proper_weight_ge_inv_of_interval {b : Bool} {n p : ℕ} {A : Finset ℕ}
    (hG : Greedy b n A) (hp : p.Prime)
    (hlo : 2*p+2 ≤ n) (hhi : n < 3*p) :
    1/(n:ℝ) ≤ properWeight n A := by
  classical
  obtain ⟨m,hm,_⟩ := prime_interval_forces_proper hG hp hlo hhi
  have hmi := Finset.mem_Ico.mp (hG.1.1 (Finset.mem_sdiff.mp hm).1)
  unfold properWeight weight
  calc
    1/(n:ℝ) ≤ 1/((n-m:ℕ):ℝ) := by
      apply one_div_le_one_div_of_le
      · exact_mod_cast (show 0 < n-m by omega)
      · exact_mod_cast (Nat.sub_le n m)
    _ ≤ _ := Finset.single_le_sum
      (f := fun t : ℕ ↦ 1 / ((n-t : ℕ) : ℝ))
      (fun t _ ↦ one_div_nonneg.mpr (Nat.cast_nonneg (n-t))) hm

/-- Finite second-moment reduction: no probability-space machinery is
required. Given an upper bound for the sum of squares of witness
counts, bound the number of outcomes with no witness. -/
theorem finite_zero_count_second_moment {α : Type*} (S : Finset α)
    (Z : α → ℝ) (μ δ : ℝ) (hμ : 0 < μ)
    (hmean : ∑ a ∈ S, Z a = (S.card:ℝ)*μ)
    (hsecond : ∑ a ∈ S, Z a ^ 2 ≤ (S.card:ℝ)*(μ+(1+δ)*μ^2)) :
    (((S.filter fun a ↦ Z a = 0).card:ℕ):ℝ)
      ≤ (S.card:ℝ)*(1/μ+δ) := by
  classical
  let T := S.filter fun a ↦ Z a = 0
  have hlow : (T.card:ℝ)*μ^2 ≤ ∑ a ∈ S, (Z a-μ)^2 := by
    calc
      (T.card:ℝ)*μ^2 = ∑ _a ∈ T, μ^2 := by
        simp [Finset.sum_const,nsmul_eq_mul]
      _ = ∑ a ∈ T, (Z a-μ)^2 := by
        apply Finset.sum_congr rfl
        intro a ha
        have hz := (Finset.mem_filter.mp ha).2
        simp [hz]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun _ _ _ ↦ sq_nonneg _)
  have hvar : (∑ a ∈ S, (Z a-μ)^2) =
      (∑ a ∈ S, Z a ^ 2) - (S.card:ℝ)*μ^2 := by
    calc
      (∑ a ∈ S, (Z a-μ)^2) =
          ∑ a ∈ S, (Z a^2-(2*μ)*Z a+μ^2) := by
        apply Finset.sum_congr rfl
        intro a _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          hmean, Finset.sum_const,nsmul_eq_mul]
        ring
  change (T.card:ℝ) ≤ _
  have hbound : (T.card:ℝ)*μ^2 ≤ (S.card:ℝ)*(1/μ+δ)*μ^2 := by
    calc
      (T.card:ℝ)*μ^2 ≤ ∑ a ∈ S, (Z a-μ)^2 := hlow
      _ ≤ (S.card:ℝ)*(μ+δ*μ^2) := by rw [hvar]; linarith only [hsecond]
      _ = (S.card:ℝ)*(1/μ+δ)*μ^2 := by field_simp <;> ring
  by_contra hn
  have hlt := mul_lt_mul_of_pos_right (lt_of_not_ge hn) (sq_pos_of_pos hμ)
  exact (not_lt_of_ge hbound) hlt


/-- Every nonreserved prime below n is assigned to exactly one proper
translate. The existence assertion is independent of any sieve. -/
theorem nonreserved_prime_used_proper {b : Bool} {n p : ℕ} {A : Finset ℕ}
    (hG : Greedy b n A) (hp : p.Prime) (hpn : p < n)
    (hnot : ¬ ReservedPrime b n p) :
    ∃ m ∈ A \ roughSet n, p ∣ m := by
  classical
  obtain ⟨m, hm, hpm⟩ := prime_used hG hp hpn (fun hb hd ↦ hnot (Or.inl ⟨hb,hd⟩))
  exact ⟨m, Finset.mem_sdiff.mpr ⟨hm, fun hr ↦ hnot (Or.inr ⟨m,hr,hpm⟩)⟩, hpm⟩

/-- A prime factor of a selected proper translate cannot be reserved. -/
theorem proper_prime_nonreserved {b : Bool} {n m p : ℕ} {A : Finset ℕ}
    (hG : Greedy b n A) (hm : m ∈ A \ roughSet n)
    (hp : p.Prime) (hpm : p ∣ m) :
    ¬ ReservedPrime b n p := by
  classical
  intro hr
  have hmA := (Finset.mem_sdiff.mp hm).1
  rcases hr with ⟨hb,hn⟩ | ⟨t,ht,hpt⟩
  · exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hpm,hn⟩) (hG.2.1 m hmA hb)
  · have htA := rough_forced hG ht
    have hne : m ≠ t := by
      intro he
      exact (Finset.mem_sdiff.mp hm).2 (by simpa [he] using ht)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hpm,hpt⟩)
      (hG.1.2 hmA htA hne)

/-- Complete history-free characterization of an empty proper part. -/
theorem proper_empty_iff_all_reserved {b : Bool} {n : ℕ} {A : Finset ℕ}
    (hG : Greedy b n A) :
    A \ roughSet n = ∅ ↔ ∀ p : ℕ, p.Prime → p < n → ReservedPrime b n p := by
  classical
  constructor
  · intro hempty p hp hpn
    by_contra hn
    obtain ⟨m,hm,_⟩ := nonreserved_prime_used_proper hG hp hpn hn
    rw [hempty] at hm
    exact Finset.notMem_empty m hm
  · intro hall
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro m hm
    have hmA := (Finset.mem_sdiff.mp hm).1
    have hmi := Finset.mem_Ico.mp (hG.1.1 hmA)
    have hm1 : m ≠ 1 := by
      intro he
      exact (Finset.mem_sdiff.mp hm).2
        (Finset.mem_filter.mpr ⟨hG.1.1 hmA,Or.inl he⟩)
    obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd hm1
    have hpn := (Nat.le_of_dvd (by omega : 0 < m) hpm).trans_lt hmi.2
    exact proper_prime_nonreserved hG hm hp hpm (hall p hp hpn)

/-- A sharp local obstruction in the zero-included convention: when n
is divisible by every prime through D, all offsets 2..D are forbidden. -/
theorem initial_zero_prefix_blocked {n D : ℕ} {A : Finset ℕ}
    (hG : Greedy true n A) (hn : D < n)
    (hdiv : ∀ p : ℕ, p.Prime → p ≤ D → p ∣ n) :
    ∀ d : ℕ, 2 ≤ d → d ≤ D → n-d ∉ A := by
  intro d hd hdD hm
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (show d ≠ 1 by omega)
  have hpD := (Nat.le_of_dvd (by omega : 0 < d) hpd).trans hdD
  have hpn := hdiv p hp hpD
  exact selected_avoids_prime_of_dvd_n hG hm hp hpn (Nat.dvd_sub hpn hpd)

/-- In the no-zero convention offset 1 is selected, and if n-1 is a
multiple of every prime through D, that translate blocks offsets 3..D. -/
theorem no_zero_prefix_blocked {n D : ℕ} {A : Finset ℕ}
    (hG : Greedy false n A) (hn : D < n)
    (hdiv : ∀ p : ℕ, p.Prime → p ≤ D → p ∣ n-1) :
    ∀ d : ℕ, 3 ≤ d → d ≤ D → n-d ∉ A := by
  intro d hd hdD hm
  have hn1 : n-1 ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr (by omega)
  have h1R : n-1 ∈ roughSet n := by
    classical
    apply Finset.mem_filter.mpr
    refine ⟨hn1, Or.inr ?_⟩
    intro p hp _
    have hp2 := hp.two_le
    omega
  have h1 := rough_forced hG h1R
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (show d-1 ≠ 1 by omega)
  have hpD := (Nat.le_of_dvd (by omega : 0 < d-1) hpd).trans (by omega : d-1 ≤ D)
  have hpn := hdiv p hp hpD
  have hpm := Nat.dvd_sub hpn hpd
  have heq : n-1-(d-1)=n-d := by omega
  rw [heq] at hpm
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hpm,hpn⟩)
    (hG.1.2 hm h1 (by omega))

/-- Weighted triangular count behind the random-sieve pair estimate.
If differences run through a,2a,...,ka and h≥ak+1, then the number
of ordered pairs 2 Σ (h-aj) is at most h(h-1)/a. This algebraic form
uses no floors or probability. -/
theorem triangular_pair_bound (a h k : ℝ)
    (ha : 1 ≤ a) (hk : 0 ≤ k) (hr : 1 ≤ h-a*k) :
    a*k*(2*h-a*(k+1)) ≤ h*(h-1) := by
  have h1 := mul_nonneg (mul_nonneg (show 0 ≤ a by linarith) hk)
    (show 0 ≤ a-1 by linarith)
  have h2 := mul_nonneg (show 0 ≤ h-a*k by linarith)
    (show 0 ≤ h-a*k-1 by linarith)
  nlinarith only [h1,h2]

end Erdos460
