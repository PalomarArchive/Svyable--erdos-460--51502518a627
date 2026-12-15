import Finite

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Erdos460.OwnerArity

/-- Strict anchored descending scan with exactly one candidate prohibited.
All other admissibility decisions are mandatory. -/
structure GreedyExcept (n hole : ℕ) (A : Finset ℕ) : Prop where
  admissible : Erdos460.Admissible n A
  anchor : ∀ m ∈ A, Nat.Coprime m n
  omitted : hole ∉ A
  accept : ∀ m ∈ Finset.Ico 1 n, m ≠ hole → Nat.Coprime m n →
    (∀ b ∈ A, m < b → Nat.Coprime m b) → m ∈ A

def owners (A : Finset ℕ) (m : ℕ) : Finset ℕ :=
  A.filter fun y => ¬ Nat.Coprime m y

/-- The anchor is handled separately. The unit has no prime support. -/
def Local (k n : ℕ) (A : Finset ℕ) : Prop :=
  ∀ m ∈ Finset.Ico 2 n, Nat.Coprime m n → (owners A m).card ≤ k →
    ∃ y ∈ A, m ≤ y ∧ ¬ Nat.Coprime m y

private theorem coprime_next (x : ℕ) : Nat.Coprime x (x+1) := by
  by_contra hc
  obtain ⟨q,hq,hqx,hqy⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have hd := Nat.dvd_sub hqy hqx
  have he : x+1-x = 1 := by omega
  rw [he] at hd
  exact hq.not_dvd_one hd

private theorem odd_not_two_dvd {x : ℕ} (hx : x % 2 = 1) : ¬ 2 ∣ x := by
  intro hd
  have hh := Nat.mod_eq_zero_of_dvd hd
  omega

private theorem coprime_plus_two {P : ℕ} (hodd : P % 2 = 1) :
    Nat.Coprime P (P+2) := by
  by_contra hc
  obtain ⟨q,hq,hqp,hqn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have hd := Nat.dvd_sub hqn hqp
  have he : P+2-P = 2 := by omega
  rw [he] at hd
  have hq2 : q = 2 := ((Nat.prime_two.dvd_iff_eq hq.ne_one).mp hd).symm
  exact odd_not_two_dvd hodd (hq2 ▸ hqp)

/-- All arity tests are necessary and sufficient; ownership alone is not.
The unit is required separately because it has no conflicting owner. -/
theorem greedy_iff_local_all {n : ℕ} {A : Finset ℕ}
    (hA : Erdos460.Admissible n A)
    (hanchor : ∀ m ∈ A, Nat.Coprime m n) (hone : 1 ∈ A) :
    Erdos460.Greedy true n A ↔ Local A.card n A := by
  classical
  constructor
  · intro h m hm hc _
    by_cases hex : ∃ y ∈ A, m ≤ y ∧ ¬ Nat.Coprime m y
    · exact hex
    · have hm' := Finset.mem_Ico.mp hm
      have ha : m ∈ A := h.2.2 m (Finset.mem_Ico.mpr (by omega))
        (fun _ => hc) (fun y hy hlt => by
          by_contra hnc
          exact hex ⟨y,hy,hlt.le,hnc⟩)
      have hnc : ¬ Nat.Coprime m m := by
        simpa [Nat.Coprime] using (show m ≠ 1 by omega)
      exact (hex ⟨m,ha,le_rfl,hnc⟩).elim
  · intro h
    refine ⟨hA,fun m hm _ => hanchor m hm,?_⟩
    intro m hm hc hprev
    have hm' := Finset.mem_Ico.mp hm
    by_cases he : m = 1
    · simpa [he] using hone
    have hcard : (owners A m).card ≤ A.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    obtain ⟨y,hy,hmy,hnc⟩ := h m (Finset.mem_Ico.mpr (by omega)) (hc rfl) hcard
    by_cases heq : m = y
    · simpa [heq] using hy
    · exact (hnc (hprev y hy (by omega))).elim

/-- A genuine scan must take the odd translate P immediately after P+1. -/
theorem true_takes_hole {P : ℕ} {A : Finset ℕ}
    (h : Erdos460.Greedy true (P+2) A) (hP : 0 < P)
    (hodd : P % 2 = 1) : P ∈ A := by
  apply h.2.2 P (Finset.mem_Ico.mpr (by omega))
  · intro _
    exact coprime_plus_two hodd
  · intro b hb hlt
    have hb' := Finset.mem_Ico.mp (h.1.1 hb)
    have he : b = P+1 := by omega
    rw [he]
    exact coprime_next P

theorem skip_first {P : ℕ} {A : Finset ℕ} (h : GreedyExcept (P+2) P A) :
    P+1 ∈ A := by
  apply h.accept (P+1) (Finset.mem_Ico.mpr (by omega)) (by omega)
  · simpa [Nat.add_assoc] using coprime_next (P+1)
  · intro b hb hlt
    have hb' := Finset.mem_Ico.mp (h.admissible.1 hb)
    omega

private theorem larger_multiple {P p y : ℕ} (hp : 2 < p)
    (hPp : p ∣ P) (hpy : p ∣ y) (hP : 2*p < P)
    (hlo : P-2*p < y) (hhi : y ≤ P+2) :
    y = P ∨ y = P-p := by
  by_cases hPy : P < y
  · have hle := Nat.le_of_dvd (by omega : 0 < y-P) (Nat.dvd_sub hpy hPp)
    omega
  by_cases he : y = P
  · exact Or.inl he
  obtain ⟨k,hk⟩ := Nat.dvd_sub hPp hpy
  have hkpos : 0 < k := by
    by_contra! hbad
    have he0 : k = 0 := by omega
    rw [he0,Nat.mul_zero] at hk
    omega
  have hklt : k < 2 := by
    by_contra! hbad
    have hmul := Nat.mul_le_mul_left p hbad
    omega
  have hk1 : k = 1 := by omega
  rw [hk1,Nat.mul_one] at hk
  exact Or.inr (by omega)

/-- Every small odd prime gets its own first eligible odd multiple
after the omitted primorial mark. This uses the genuine rule at all
other marks, not a freely assigned prime owner. -/
theorem skip_forces_owner {P B p : ℕ} {A : Finset ℕ}
    (h : GreedyExcept (P+2) P A) (hodd : P % 2 = 1)
    (hdiv : ∀ q : ℕ, q.Prime → q ≤ B → q ≠ 2 → q ∣ P)
    (hp : p.Prime) (hp2 : 2 < p) (hpodd : p % 2 = 1)
    (hpB : 2*p+2 ≤ B) (hP : 2*p < P) :
    P-2*p ∈ A := by
  let m := P-2*p
  have hm0 : 0 < m := by dsimp [m]; omega
  have hmod : m % 2 = 1 := by dsimp [m]; omega
  have hPp : p ∣ P := hdiv p hp (by omega) (by omega)
  have hfirst := skip_first h
  have common {y : ℕ} (hy : m < y) (hyn : y ≤ P+2)
      (hc : ¬ Nat.Coprime m y) : p ∣ y := by
    obtain ⟨q,hq,hqm,hqy⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hqle := Nat.le_of_dvd (Nat.sub_pos_of_lt hy) (Nat.dvd_sub hqy hqm)
    have hqB : q ≤ B := by dsimp [m] at *; omega
    have hq2 : q ≠ 2 := by
      intro he
      exact odd_not_two_dvd hmod (he ▸ hqm)
    have hqP := hdiv q hq hqB hq2
    have hgap := Nat.dvd_sub hqP hqm
    have he : P-m = 2*p := by dsimp [m]; omega
    rw [he] at hgap
    have hqp : q = p := by
      rcases hq.dvd_mul.mp hgap with h2 | hp'
      · exact (hq2 (((Nat.prime_two.dvd_iff_eq hq.ne_one).mp h2).symm)).elim
      · exact ((hp.dvd_iff_eq hq.ne_one).mp hp').symm
    exact hqp ▸ hqy
  change m ∈ A
  apply h.accept m (Finset.mem_Ico.mpr (by dsimp [m]; omega)) (by dsimp [m]; omega)
  · by_contra hc
    have hd := common (y := P+2) (by dsimp [m]; omega) le_rfl hc
    have hgap := Nat.dvd_sub hd hPp
    have he : P+2-P = 2 := by omega
    rw [he] at hgap
    have hle := Nat.le_of_dvd (by decide : 0 < 2) hgap
    omega
  · intro y hy hlt
    by_contra hc
    have hy' := Finset.mem_Ico.mp (h.admissible.1 hy)
    have hpy := common hlt (by omega) hc
    have hcases := larger_multiple hp2 hPp hpy hP (by simpa [m] using hlt) (by omega)
    rcases hcases with he | he
    · exact h.omitted (he ▸ hy)
    · have hy2 : 2 ∣ y := Nat.dvd_of_mod_eq_zero (by omega)
      have hf2 : 2 ∣ P+1 := Nat.dvd_of_mod_eq_zero (by omega)
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨2,Nat.prime_two,hy2,hf2⟩)
        (h.admissible.2 hy hfirst (by omega))

/-- Different forced small-prime marks give different conflicting owners
of the skipped candidate. No multiplicity is counted twice. -/
theorem skip_owner_card {P B : ℕ} {A F : Finset ℕ}
    (h : GreedyExcept (P+2) P A) (hodd : P % 2 = 1)
    (hdiv : ∀ q : ℕ, q.Prime → q ≤ B → q ≠ 2 → q ∣ P)
    (hF : ∀ p ∈ F, p.Prime ∧ 2 < p ∧ p % 2 = 1 ∧ 2*p+2 ≤ B ∧ 2*p < P) :
    F.card ≤ (owners A P).card := by
  classical
  have hsub : F.image (fun p : ℕ => P-2*p) ⊆ owners A P := by
    intro m hm
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨hpp,hp2,hpo,hpB,hP⟩ := hF p hp
    have hsel := skip_forces_owner h hodd hdiv hpp hp2 hpo hpB hP
    have hpd := hdiv p hpp (by omega) (by omega)
    have hp2p : p ∣ 2*p := ⟨2,by omega⟩
    exact Finset.mem_filter.mpr ⟨hsel,
      Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hpp,hpd,Nat.dvd_sub hpd hp2p⟩⟩
  have hi : Set.InjOn (fun p : ℕ => P-2*p) (F : Set ℕ) := by
    intro p hp q hq he
    have hpp := (hF p hp).2.2.2.2
    have hqq := (hF q hq).2.2.2.2
    change P-2*p = P-2*q at he
    omega
  have heq : (F.image (fun p : ℕ => P-2*p)).card = F.card :=
    Finset.card_image_iff.mpr hi
  rw [← heq]
  exact Finset.card_le_card hsub

/-- Skipping one mark passes k-local tests if the skipped mark has
strictly more than k conflicting owners. -/
theorem skip_local {k n hole : ℕ} {A : Finset ℕ}
    (h : GreedyExcept n hole A) (hmany : k < (owners A hole).card) :
    Local k n A := by
  classical
  intro m hm hc hcard
  have hm' := Finset.mem_Ico.mp hm
  by_cases he : m = hole
  · subst m
    omega
  by_cases hex : ∃ y ∈ A, m ≤ y ∧ ¬ Nat.Coprime m y
  · exact hex
  · have ha := h.accept m (Finset.mem_Ico.mpr (by omega)) he hc
      (fun y hy hlt => by
        by_contra hnc
        exact hex ⟨y,hy,hlt.le,hnc⟩)
    have hnc : ¬ Nat.Coprime m m := by
      simpa [Nat.Coprime] using (show m ≠ 1 by omega)
    exact (hex ⟨m,ha,le_rfl,hnc⟩).elim

/-- Finite bridge for arbitrary arity. This takes an actual one-hole scan
and explicitly lists all hypotheses on the odd primorial and small primes. -/
theorem arity_obstruction {k P B : ℕ} {A F : Finset ℕ}
    (h : GreedyExcept (P+2) P A) (hP : 0 < P) (hodd : P % 2 = 1)
    (hdiv : ∀ q : ℕ, q.Prime → q ≤ B → q ≠ 2 → q ∣ P)
    (hF : ∀ p ∈ F, p.Prime ∧ 2 < p ∧ p % 2 = 1 ∧ 2*p+2 ≤ B ∧ 2*p < P)
    (hk : k < F.card) :
    Local k (P+2) A ∧ ¬ Erdos460.Greedy true (P+2) A := by
  refine ⟨skip_local h (lt_of_lt_of_le hk (skip_owner_card h hodd hdiv hF)),?_⟩
  intro hg
  exact h.omitted (true_takes_hole hg hP hodd)

/-- Prime-factor confinement in the genuine prefix. Any odd prime
dividing the positive gap from P is already owned at offset 2. -/
theorem true_prefix_no_odd_factor {P B d q : ℕ} {A : Finset ℕ}
    (h : Erdos460.Greedy true (P+2) A) (hodd : P % 2 = 1)
    (hdiv : ∀ p : ℕ, p.Prime → p ≤ B → p ≠ 2 → p ∣ P)
    (hd : 0 < d) (hdP : d < P) (hdB : d ≤ B)
    (hm : P-d ∈ A) (hq : q.Prime) (hq2 : q ≠ 2) :
    ¬ q ∣ d := by
  intro hqd
  have hPsel := true_takes_hole h (by omega) hodd
  have hqP := hdiv q hq (le_trans (Nat.le_of_dvd hd hqd) hdB) hq2
  have hqm := Nat.dvd_sub hqP hqd
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,hqm,hqP⟩)
    (h.1.2 hm hPsel (by omega))

/-- Concrete, strict anchored positive and false histories at the first
possible binary obstruction. The anchor 107 is not in these finsets. -/
def actual107 : Finset ℕ :=
  {106,105,103,101,97,89,83,79,73,71,67,61,59,47,43,41,37,31,29,23,19,17,13,11,1}

def fake107 : Finset ℕ :=
  {106,103,101,99,97,95,91,89,83,79,73,71,67,61,59,47,43,41,37,31,29,23,17,1}

theorem actual107_greedy : Erdos460.Greedy true 107 actual107 := by
  refine ⟨⟨by decide,?_⟩,?_,?_⟩
  · intro x hx y hy hxy
    exact (show ∀ x ∈ actual107, ∀ y ∈ actual107, x ≠ y → Nat.Coprime x y from by decide)
      x hx y hy hxy
  · intro m hm _
    exact (show ∀ m ∈ actual107, Nat.Coprime m 107 from by decide) m hm
  · intro m hm hc hp
    exact (show ∀ m ∈ Finset.Ico 1 107, Nat.Coprime m 107 →
      (∀ b ∈ actual107, m < b → Nat.Coprime m b) → m ∈ actual107 from by decide)
      m hm (hc rfl) hp

theorem fake107_skip : GreedyExcept 107 105 fake107 := by
  refine ⟨⟨by decide,?_⟩,by decide,by decide,by decide⟩
  intro x hx y hy hxy
  exact (show ∀ x ∈ fake107, ∀ y ∈ fake107, x ≠ y → Nat.Coprime x y from by decide)
    x hx y hy hxy

theorem fake107_owners : owners fake107 105 = {99,95,91} := by decide

theorem fake107_binary : Local 2 107 fake107 :=
  skip_local fake107_skip (by decide)

theorem fake107_not_ternary : ¬ Local 3 107 fake107 := by
  intro h
  have hx := h 105 (by decide) (by decide) (by decide)
  exact (show ¬ (∃ y ∈ fake107, 105 ≤ y ∧ ¬ Nat.Coprime 105 y) from by decide) hx

theorem fake107_not_greedy : ¬ Erdos460.Greedy true 107 fake107 := by
  intro h
  exact fake107_skip.omitted (true_takes_hole (P := 105) h (by decide) (by decide))

/-- Stronger than complete prime ownership: every nonunit candidate
has a conflict with the anchor or a selected positive translate. -/
theorem fake107_cover : ∀ m ∈ Finset.Ico 2 107,
    ¬ Nat.Coprime m 107 ∨ ∃ y ∈ fake107, ¬ Nat.Coprime m y := by decide

end Erdos460.OwnerArity

#print axioms Erdos460.OwnerArity.greedy_iff_local_all
#print axioms Erdos460.OwnerArity.true_takes_hole
#print axioms Erdos460.OwnerArity.skip_forces_owner
#print axioms Erdos460.OwnerArity.skip_owner_card
#print axioms Erdos460.OwnerArity.skip_local
#print axioms Erdos460.OwnerArity.arity_obstruction
#print axioms Erdos460.OwnerArity.true_prefix_no_odd_factor
#print axioms Erdos460.OwnerArity.actual107_greedy
#print axioms Erdos460.OwnerArity.fake107_skip
#print axioms Erdos460.OwnerArity.fake107_owners
#print axioms Erdos460.OwnerArity.fake107_binary
#print axioms Erdos460.OwnerArity.fake107_not_ternary
#print axioms Erdos460.OwnerArity.fake107_not_greedy
#print axioms Erdos460.OwnerArity.fake107_cover
