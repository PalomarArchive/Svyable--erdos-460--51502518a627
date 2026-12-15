import AcquisitionFixedPoint

/-! Binary CRT wheel for the actual strict anchored scan.
The analytic sparse-batch construction is separate (BinaryWheel.md). -/
namespace Erdos460.BinaryWheel
open Erdos460.Acquisition

def Wheel (n D : Nat) : Prop :=
  ∀ p, Prime p → p ≤ D → p ∣ n ∨ p ∣ n-1

def Eligible (n a : Nat) : Prop :=
  Nat.Coprime (n-a) n ∧ Nat.Coprime (n-a) (n-1)

theorem consecutive_no_common {n p : Nat} (hn : 0 < n) (hp : Prime p)
    (hpn : p ∣ n) (hpn1 : p ∣ n-1) : False := by
  have h := Nat.dvd_sub hpn hpn1
  rw [show n-(n-1)=1 by omega] at h
  have h1 := Nat.dvd_one.mp h
  have := hp.1
  omega

theorem selected_one {n : Nat} {S : Nat → Prop} (h : Greedy n S)
    (hn : 1 < n) : S 1 := by
  apply (h 1).mpr
  refine ⟨hn, ?_⟩
  intro b hb _
  have he : b = 0 := by omega
  subst b
  simp only [Nat.sub_zero]
  apply (coprime_iff_no_common_prime (by omega : 0 < n-1)).mpr
  intro p hp hpn1 hpn
  exact consecutive_no_common (by omega) hp hpn hpn1

theorem selected_eligible {n a : Nat} {S : Nat → Prop} (h : Greedy n S)
    (ha : 1 < a) (hs : S a) : Eligible n a := by
  have hh := (h a).mp hs
  have h0 := greedy_zero h (by have := hh.1; omega)
  have h1 := selected_one h (by have := hh.1; omega)
  exact ⟨by simpa using hh.2 0 (by omega) h0,
    hh.2 1 ha h1⟩

theorem eligible_odd {n a : Nat} (hn : 0 < n) (h : Eligible n a) :
    ¬ 2 ∣ n-a := by
  intro h2
  by_cases hn2 : 2 ∣ n
  · exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) h2 hn2 h.1
  · have hn1 : 2 ∣ n-1 := by omega
    exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) h2 hn1 h.2

/-- Both initial owners eliminate one parity. A collision of two remaining
marks has even gap, and a witness outside the binary wheel. -/
theorem eligible_collision_gap {n D a b p : Nat} (hw : Wheel n D)
    (hD : 2 ≤ D) (hb : b < a) (ha : a < n)
    (hea : Eligible n a) (heb : Eligible n b)
    (hp : Prime p) (hpa : p ∣ n-a) (hpb : p ∣ n-b) :
    D < p ∧ 2*p ≤ a-b := by
  have hpD : D < p := by
    by_cases hle : p ≤ D
    · rcases hw p hp hle with hn | hn
      · exact False.elim (Nat.not_coprime_of_dvd_of_dvd hp.1 hpa hn hea.1)
      · exact False.elim (Nat.not_coprime_of_dvd_of_dvd hp.1 hpa hn hea.2)
    · omega
  have hgap := Nat.dvd_sub hpb hpa
  rw [show n-b-(n-a)=a-b by omega] at hgap
  have hpodd : ¬ 2 ∣ p := by
    intro h2
    rcases hp.2 2 h2 with he | he <;> omega
  have hgap2 : 2 ∣ a-b := by
    have h1 := eligible_odd (by omega : 0 < n) hea
    have h2 := eligible_odd (by omega : 0 < n) heb
    omega
  have hne : a-b ≠ p := by
    intro he
    rw [he] at hgap2
    exact hpodd hgap2
  obtain ⟨k,hk⟩ := hgap
  have hk2 : 2 ≤ k := by
    by_cases hk0 : k = 0
    · subst k
      simp at hk
      omega
    by_cases hk1 : k = 1
    · subst k
      simp at hk
      exact False.elim (hne hk)
    omega
  refine ⟨hpD, ?_⟩
  calc
    2*p = p*2 := Nat.mul_comm _ _
    _ ≤ p*k := Nat.mul_le_mul_left p hk2
    _ = a-b := hk.symm

/-- Exact acceptance up to the sharp extended cutoff. -/
theorem wheel_exact {n D a : Nat} {S : Nat → Prop} (h : Greedy n S)
    (hw : Wheel n D) (hD : 2 ≤ D) (ha : 1 < a) (han : a < n)
    (hcut : a ≤ 2*D+3) : S a ↔ Eligible n a := by
  constructor
  · exact selected_eligible h ha
  · intro he
    apply (h a).mpr
    refine ⟨han, ?_⟩
    intro b hb hs
    by_cases hb0 : b = 0
    · simpa [hb0] using he.1
    by_cases hb1 : b = 1
    · simpa [hb1] using he.2
    have hb2 : 1 < b := by omega
    apply (coprime_iff_no_common_prime (by omega : 0 < n-a)).mpr
    intro p hp hpa hpb
    have hg := eligible_collision_gap hw hD hb han he
      (selected_eligible h hb2 hs) hp hpa hpb
    omega

theorem coprime_complement {n a : Nat} (ha : 0 < a) (han : a < n) :
    Nat.Coprime (n-a) n ↔ Nat.Coprime a n := by
  rw [coprime_iff_no_common_prime (by omega : 0 < n-a),
      coprime_iff_no_common_prime ha]
  constructor
  · intro h p hp hpa hpn
    exact h p hp (Nat.dvd_sub hpn hpa) hpn
  · intro h p hp hpa hpn
    have hd := Nat.dvd_sub hpn hpa
    rw [show n-(n-a)=a by omega] at hd
    exact h p hp hd hpn

theorem eligible_iff {n a : Nat} (ha : 1 < a) (han : a < n) :
    Eligible n a ↔ Nat.Coprime a n ∧ Nat.Coprime (a-1) (n-1) := by
  have h1 := coprime_complement (n:=n) (a:=a) (by omega) han
  have h2 := coprime_complement (n:=n-1) (a:=a-1) (by omega) (by omega)
  rw [show n-1-(a-1)=n-a by omega] at h2
  exact ⟨fun h => ⟨h1.mp h.1,h2.mp h.2⟩, fun h => ⟨h1.mpr h.1,h2.mpr h.2⟩⟩

/-- On the wheel, selected offsets and their predecessor are smooth over
complementary prime sets. This is an exact characterization, not just a sieve. -/
theorem wheel_smooth_iff {n D a : Nat} {S : Nat → Prop} (h : Greedy n S)
    (hw : Wheel n D) (hD : 2 ≤ D) (ha : 1 < a) (han : a < n)
    (haD : a ≤ D) :
    S a ↔ (∀ p, Prime p → p ∣ a → p ∣ n-1) ∧
      (∀ p, Prime p → p ∣ a-1 → p ∣ n) := by
  rw [wheel_exact h hw hD ha han (by omega), eligible_iff ha han]
  constructor
  · rintro ⟨h1,h2⟩
    constructor
    · intro p hp hpa
      have hpD := Nat.le_trans (Nat.le_of_dvd (by omega : 0 < a) hpa) haD
      rcases hw p hp hpD with hn | hn
      · exact False.elim (Nat.not_coprime_of_dvd_of_dvd hp.1 hpa hn h1)
      · exact hn
    · intro p hp hpa
      have hpD : p ≤ D := by
        have := Nat.le_of_dvd (by omega : 0 < a-1) hpa
        omega
      rcases hw p hp hpD with hn | hn
      · exact hn
      · exact False.elim (Nat.not_coprime_of_dvd_of_dvd hp.1 hpa hn h2)
  · rintro ⟨h1,h2⟩
    constructor
    · apply (coprime_iff_no_common_prime (by omega : 0 < a)).mpr
      intro p hp hpa hpn
      exact consecutive_no_common (by omega) hp hpn (h1 p hp hpa)
    · apply (coprime_iff_no_common_prime (by omega : 0 < a-1)).mpr
      intro p hp hpa hpn1
      exact consecutive_no_common (by omega) hp (h2 p hp hpa) hpn1

theorem wheel_two (n : Nat) (hn : 0 < n) : Wheel n 2 := by
  intro p hp hp2
  have he : p = 2 := by have := hp.1; omega
  subst p
  omega

/-- Positive control at the inclusive cutoff a = 2D+3. -/
theorem boundary_positive {S : Nat → Prop} (h : Greedy 12 S) : S 7 := by
  apply (wheel_exact h (wheel_two 12 (by decide)) (by decide) (by decide)
    (by decide) (by decide)).mpr
  exact ⟨by decide, by decide⟩

/-- Actual chronological falsifier to extending the cutoff by even one. -/
theorem sharp_boundary {S : Nat → Prop} (h : Greedy 11 S) :
    Wheel 11 2 ∧ Eligible 11 8 ∧ S 2 ∧ ¬ S 8 := by
  have hw := wheel_two 11 (by decide)
  have hs2 : S 2 := (wheel_exact h hw (by decide) (by decide)
    (by decide) (by decide)).mpr ⟨by decide, by decide⟩
  refine ⟨hw,⟨by decide,by decide⟩,hs2,?_⟩
  intro hs8
  have hc := greedy_pairwise h hs8 hs2 (by decide : (8 : Nat) ≠ 2)
  exact (by decide : ¬ Nat.Coprime (11-8) (11-2)) hc

#print axioms consecutive_no_common
#print axioms selected_one
#print axioms selected_eligible
#print axioms eligible_odd
#print axioms eligible_collision_gap
#print axioms wheel_exact
#print axioms coprime_complement
#print axioms eligible_iff
#print axioms wheel_smooth_iff
#print axioms wheel_two
#print axioms boundary_positive
#print axioms sharp_boundary
end Erdos460.BinaryWheel
