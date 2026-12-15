import AcquisitionFixedPoint

/-!
Clean-room finite bridge: three actual owners in a prescribed wheel.
Strict anchored scan, imported unchanged from AcquisitionFixedPoint.
No Mathlib, CRT or analytic hypotheses hidden in the declarations.
-/
namespace Erdos460.Acquisition.ThreeOwner

/-- All primes in the prefix wheel are already incident to 0, 1, or b.
The wheel below b belongs to the anchor; b itself is the first missing
prime, incident to offset 1; larger primes belong to offset b. -/
structure Wheel (n b D : Nat) : Prop where
  prime_b : Prime b
  big_b : 5 ≤ b
  b_le_D : b ≤ D
  strict : D < n
  small : ∀ q, Prime q → q < b → q ∣ n
  middle : b ∣ n-1
  large : ∀ q, Prime q → b < q → q ≤ D → q ∣ n-b

theorem prime_dvd_prime_eq {p q : Nat} (hp : Prime p) (hq : Prime q)
    (h : p ∣ q) : p=q := (hq.2 p h).resolve_left (by have := hp.1; omega)

theorem prime_two : Prime 2 := by
  refine ⟨by decide,?_⟩
  intro d hd
  have hle := Nat.le_of_dvd (by decide : 0<2) hd
  have hn : d ≠ 0 := by
    intro he
    subst d
    simp at hd
  omega

theorem one_selected {n : Nat} {S : Nat → Prop} (g : Greedy n S) (hn : 1<n) :
    S 1 := by
  apply (g 1).mpr
  refine ⟨hn,?_⟩
  intro a ha _
  have he : a=0 := by omega
  subst a
  apply (coprime_iff_no_common_prime (by omega : 0<n-1)).mpr
  intro p hp hpd hpn
  simp only [Nat.sub_zero] at hpn
  have h := Nat.dvd_sub hpn hpd
  rw [show n-(n-1)=1 by omega] at h
  have hle := Nat.le_of_dvd (by decide : 0<1) h
  have := hp.1
  omega

/-- Chronology is essential: b is actually acquired, not an assigned
but infeasible owner. Every possible common prime before b is too small. -/
theorem b_selected {n b D : Nat} {S : Nat → Prop}
    (w : Wheel n b D) (g : Greedy n S) : S b := by
  have hbn := Nat.lt_of_le_of_lt w.b_le_D w.strict
  apply (g b).mpr
  refine ⟨hbn,?_⟩
  intro a ha _
  apply (coprime_iff_no_common_prime (by omega : 0<n-b)).mpr
  intro q hq hqb hqa
  have hgap := Nat.dvd_sub hqa hqb
  rw [show n-a-(n-b)=b-a by omega] at hgap
  have hql := Nat.le_of_dvd (by omega : 0<b-a) hgap
  have hqle : q≤b := by omega
  by_cases he : q=b
  · subst q
    have hh := Nat.dvd_add hqb (Nat.dvd_refl b)
    rw [show n-b+b=n by omega] at hh
    have hv := Nat.dvd_sub hh w.middle
    rw [show n-(n-1)=1 by omega] at hv
    have hle := Nat.le_of_dvd (by decide : 0<1) hv
    have := w.big_b
    omega
  · have hqn := w.small q hq (by omega)
    have hd := Nat.dvd_sub hqn hqb
    rw [show n-(n-b)=b by omega] at hd
    exact he (prime_dvd_prime_eq hq w.prime_b hd)

theorem no_before_b {n b D d : Nat} {S : Nat → Prop}
    (w : Wheel n b D) (g : Greedy n S) (hd : 1<d) (hdb : d<b) : ¬S d := by
  intro hs
  obtain ⟨q,hq,hqd⟩ := prime_factor hd
  have hqle := Nat.le_of_dvd (by omega : 0<d) hqd
  have hqn := w.small q hq (by omega)
  have hmark := Nat.dvd_sub hqn hqd
  have hn : 0<n := by have := w.strict; omega
  exact Nat.not_coprime_of_dvd_of_dvd hq.1 hmark (by simpa using hqn)
    (greedy_pairwise g hs (greedy_zero g hn) (by omega))

/-- The selected marks after b, up to D, are exactly the D-rough marks.
All small primes have real prior owners; no arbitrary assignment is used. -/
theorem after_b_iff_rough {n b D d : Nat} {S : Nat → Prop}
    (w : Wheel n b D) (g : Greedy n S) (hb : b<d) (hD : d≤D) :
    S d ↔ ∀ q, Prime q → q ∣ n-d → D<q := by
  have hdn : d<n := Nat.lt_of_le_of_lt hD w.strict
  have h0 := greedy_zero g (by omega : 0<n)
  have h1 := one_selected g (by have := w.big_b; omega : 1<n)
  have hbs := b_selected w g
  constructor
  · intro hs q hq hqd
    by_cases hgt : D<q
    · exact hgt
    exfalso
    have hqD : q≤D := by omega
    by_cases hqb : q<b
    · exact Nat.not_coprime_of_dvd_of_dvd hq.1 hqd
        (by simpa using w.small q hq hqb)
        (greedy_pairwise g hs h0 (by omega))
    · by_cases he : q=b
      · subst q
        exact Nat.not_coprime_of_dvd_of_dvd hq.1 hqd w.middle
          (greedy_pairwise g hs h1 (by have := w.big_b; omega))
      · exact Nat.not_coprime_of_dvd_of_dvd hq.1 hqd (w.large q hq (by omega) hqD)
          (greedy_pairwise g hs hbs (by omega))
  · intro hr
    apply (g d).mpr
    refine ⟨hdn,?_⟩
    intro a ha _
    apply (coprime_iff_no_common_prime (by omega : 0<n-d)).mpr
    intro q hq hqd hqa
    have hg := Nat.dvd_sub hqa hqd
    rw [show n-a-(n-d)=d-a by omega] at hg
    have hle := Nat.le_of_dvd (by omega : 0<d-a) hg
    have hh := hr q hq hqd
    omega

/-- The selected offsets beyond b lie on the shifted b-smooth set.
This is the finite part of the convergent Euler-product prefix bound. -/
theorem selected_shift_smooth {n b D d : Nat} {S : Nat → Prop}
    (w : Wheel n b D) (g : Greedy n S) (hb : b<d) (hD : d≤D)
    (hs : S d) : ∀ q, Prime q → q ∣ d-b → q≤b := by
  intro q hq hqdiv
  by_cases hle : q≤b
  · exact hle
  exfalso
  have hqb : b<q := by omega
  have hqD : q≤D := Nat.le_trans (Nat.le_of_dvd (by omega : 0<d-b) hqdiv) (by omega)
  have hh := Nat.dvd_sub (w.large q hq hqb hqD) hqdiv
  have hdn := w.strict
  rw [show n-b-(d-b)=n-d by omega] at hh
  have hr := (after_b_iff_rough w g hb hD).mp hs q hq hh
  omega

theorem prime_dvd_two_mul {q p : Nat} (hq : Prime q) (hp : Prime p)
    (h : q ∣ 2*p) : q=2 ∨ q=p := by
  by_cases he : q=2
  · exact Or.inl he
  · right
    have hc : Nat.Coprime q 2 := by
      apply (coprime_iff_no_common_prime (by have := hq.1; omega : 0<q)).mpr
      intro r hr hrq hr2
      exact he ((prime_dvd_prime_eq hr hq hrq).symm.trans (prime_dvd_prime_eq hr prime_two hr2))
    exact prime_dvd_prime_eq hq hp (hc.dvd_of_dvd_mul_left h)

/-- The real owner b blocks the row b+2p. All other prime factors of
the row's mark exceed D. The only conditions on the row are the exact
finite congruence exclusions supplied by the two earlier owners. -/
theorem quarter_row {n b D p : Nat} {S : Nat → Prop}
    (w : Wheel n b D) (g : Greedy n S)
    (hp : Prime p) (hbp : b<p) (hD : b+2*p≤D)
    (hsmall : ∀ q, Prime q → q<b → ¬q ∣ b+2*p)
    (hmiddle : ¬ b ∣ b+2*p-1) :
    let d := b+2*p
    S b ∧ ¬ S d ∧ Nat.Coprime (n-d) n ∧ p ∣ n-d ∧
      (∀ q, Prime q → q ∣ n-d → (q=p ∨ D<q)) ∧
      (∀ q, Prime q → q ∣ n-d → d<4*q) := by
  dsimp only
  let d := b+2*p
  have hdn : d<n := Nat.lt_of_le_of_lt hD w.strict
  have hpd : p ∣ n-d := by
    have hh := Nat.dvd_sub (w.large p hp hbp (by omega)) (Nat.dvd_mul_left p 2)
    rw [show n-b-2*p=n-d by dsimp [d]; omega] at hh
    exact hh
  have huniq : ∀ q, Prime q → q ∣ n-d → q=p ∨ D<q := by
    intro q hq hqd
    by_cases hqD : D<q
    · exact Or.inr hqD
    · left
      by_cases hqb : q<b
      · have hh := Nat.dvd_sub (w.small q hq hqb) hqd
        rw [show n-(n-d)=d by omega] at hh
        exact False.elim (hsmall q hq hqb hh)
      · by_cases he : q=b
        · subst q
          have hh := Nat.dvd_sub w.middle hqd
          rw [show n-1-(n-d)=d-1 by dsimp [d]; omega] at hh
          exact False.elim (hmiddle hh)
        · have hh := Nat.dvd_sub (w.large q hq (by omega) (by omega)) hqd
          rw [show n-b-(n-d)=2*p by dsimp [d]; omega] at hh
          rcases prime_dvd_two_mul hq hp hh with he2 | hep
          · have := w.big_b
            omega
          · exact hep
  have hbs := b_selected w g
  refine ⟨hbs,?_,?_,hpd,huniq,?_⟩
  · intro hs
    exact Nat.not_coprime_of_dvd_of_dvd hp.1 hpd (w.large p hp hbp (by omega))
      (greedy_pairwise g hs hbs (by dsimp [d]; omega))
  · apply (coprime_iff_no_common_prime (by omega : 0<n-d)).mpr
    intro q hq hqd hqn
    have hh := Nat.dvd_sub hqn hqd
    rw [show n-(n-d)=d by omega] at hh
    have hql := Nat.le_of_dvd (by dsimp [d]; omega : 0<d) hh
    rcases huniq q hq hqd with he | hl
    · subst q
      have hbdiv := Nat.dvd_sub hqn (w.large p hp hbp (by omega))
      rw [show n-(n-b)=b by have := w.strict; have := w.b_le_D; omega] at hbdiv
      have hle := Nat.le_of_dvd (by have := w.big_b; omega : 0<b) hbdiv
      omega
    · omega
  · intro q hq hqd
    rcases huniq q hq hqd with he | hl
    · subst q
      omega
    · omega

/-- Concrete smallest owner/target pair in this construction: b=5,p=7. -/
theorem prime_five : Prime 5 := by
  refine ⟨by decide,?_⟩
  intro d hd
  have hle := Nat.le_of_dvd (by decide : 0<5) hd
  have hd0 : d≠0 := by intro h; subst d; simp at hd
  have hh : d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 := by omega
  rcases hh with rfl|rfl|rfl|rfl|rfl
  · exact Or.inl rfl
  · exact False.elim ((by decide : ¬2∣5) hd)
  · exact False.elim ((by decide : ¬3∣5) hd)
  · exact False.elim ((by decide : ¬4∣5) hd)
  · exact Or.inr rfl

theorem prime_seven : Prime 7 := by
  refine ⟨by decide,?_⟩
  intro d hd
  have hle := Nat.le_of_dvd (by decide : 0<7) hd
  have hd0 : d≠0 := by intro h; subst d; simp at hd
  have hh : d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 ∨ d=7 := by omega
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl rfl
  · exact False.elim ((by decide : ¬2∣7) hd)
  · exact False.elim ((by decide : ¬3∣7) hd)
  · exact False.elim ((by decide : ¬4∣7) hd)
  · exact False.elim ((by decide : ¬5∣7) hd)
  · exact False.elim ((by decide : ¬6∣7) hd)
  · exact Or.inr rfl

theorem wheel_fixture : Wheel 2263266 5 19 := by
  refine ⟨prime_five,by decide,by decide,by decide,?_,by decide,?_⟩
  · intro q hq hq5
    have hq2 := hq.1
    have hc : q=2 ∨ q=3 ∨ q=4 := by omega
    rcases hc with rfl|rfl|rfl
    · decide
    · decide
    · have hh := hq.2 2 (by decide)
      omega
  · intro q hq hq5 hq19
    have hc : q=6 ∨ q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 ∨ q=12 ∨ q=13 ∨ q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ q=19 := by omega
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · have hh := hq.2 2 (by decide)
      omega
    · decide
    · have hh := hq.2 2 (by decide)
      omega
    · have hh := hq.2 3 (by decide)
      omega
    · have hh := hq.2 2 (by decide)
      omega
    · decide
    · have hh := hq.2 2 (by decide)
      omega
    · decide
    · have hh := hq.2 2 (by decide)
      omega
    · have hh := hq.2 3 (by decide)
      omega
    · have hh := hq.2 2 (by decide)
      omega
    · decide
    · have hh := hq.2 2 (by decide)
      omega
    · decide
theorem genuine_fixture {S : Nat → Prop} (g : Greedy 2263266 S) :
    S 5 ∧ ¬S 19 ∧ Nat.Coprime (2263266-19) 2263266 ∧
      (∀ q, Prime q → q ∣ 2263266-19 → 19<4*q) := by
  have hh := quarter_row wheel_fixture g prime_seven (by decide) (by decide)
    (by
      intro q hq hlt
      have hq1 := hq.1
      have hc : q=2 ∨ q=3 ∨ q=4 := by omega
      rcases hc with rfl|rfl|rfl <;> decide)
    (by decide)
  exact ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.2.2⟩

-- Boundary controls: the anchor and middle congruence exclusions
-- really are needed in the same three-owner wheel at larger D.
theorem exclusion_controls :
    3 ∣ (5+2*11) ∧ 5 ∣ (5+2*13-1) ∧ ¬ 5 ∣ (5+2*7-1) := by decide

#print axioms genuine_fixture
#print axioms exclusion_controls

#print axioms b_selected
#print axioms no_before_b
#print axioms after_b_iff_rough
#print axioms selected_shift_smooth
#print axioms quarter_row
end Erdos460.Acquisition.ThreeOwner
