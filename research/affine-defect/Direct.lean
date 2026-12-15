import Affine

namespace Erdos460.Acquisition.Affine

/-- Denominator at least two: building the candidate below its
source prime forces it by ordinary roughness, with no root test. -/
theorem clean_rough {L : Line} {n D p d : Nat} (hD : D<n)
    (hr : Row L n D p d) (hlt : d<p) (hc : ∀ q, ¬ Hit L n d q) :
    ∀ q, Prime q → q ∣ n-d → d<q := by
  intro q hq hqd
  apply Nat.lt_of_not_ge
  intro hle
  rcases blocker hD hr hq hle hqd with h|h
  · exact hc q h
  · omega

theorem even_small {n e : Nat} {S : Nat → Prop}
    (g : Greedy n S) (he : S e) (ht : 2 ∣ n-e) : e≤1 := by
  by_cases hl : e≤1
  · exact hl
  have hen := ((g e).mp he).1
  have hs : S 1 := by
    refine (g 1).mpr ⟨by omega,?_⟩
    intro a ha _
    apply (coprime_iff_no_common_prime (by omega : 0<n-1)).mpr
    intro q hq h1 h0
    have hd := Nat.dvd_sub h0 h1
    rw [show n-a-(n-1)=1 by omega] at hd
    have := Nat.le_of_dvd (by decide : 0<1) hd
    have := hq.1
    omega
  by_cases h2 : 2 ∣ n-1
  · exact False.elim (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) ht h2
      (greedy_pairwise g he hs (by omega)))
  · have hz : 2 ∣ n-0 := by omega
    exact False.elim (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) ht hz
      (greedy_pairwise g he (greedy_zero g (by omega)) (by omega)))

/-- With one extra unit of initial clearance the arithmetic row itself
is selected. The possible midpoint for a doubled row is an even mark
at offset >1. No deadline substitution is necessary. -/
theorem clean_select {L : Line} {n D p d : Nat} {S : Nat → Prop}
    (g : Greedy n S) (hf : RootFree L S) (hD : D<n) (hr : Row L n D p d)
    (hu : L.u+1<p) (hc : ∀ q, ¬ Hit L n d q) : S d := by
  by_cases hs : S d
  · exact hs
  exfalso
  have hd := hr.2.2.2.2.1
  obtain ⟨e,q,he,hed,hq,hqd,hgap⟩ := earlier g (by omega : d<n) hs
  have hle := Nat.le_of_dvd (by omega : 0<d-e) hgap
  rcases blocker hD hr hq (by omega) hqd with hit | hqp
  · exact hc q hit
  subst q
  have hl := Nat.le_mul_of_pos_left (d-e) L.pos
  have hval := val_gap L (by omega : e≤d)
  have hn := hf e he
  have hv := hr.2.2.2.1
  have hpm : p ∣ L.b*(d-e) := Nat.dvd_trans hgap (Nat.dvd_mul_left (d-e) L.b)
  obtain ⟨k,hk⟩ := hpm
  have hk3 : k<3 := by
    by_cases h : 3≤k
    · have := Nat.mul_le_mul_left p h
      rcases hr.2.2.2.2.2 with h|⟨_,h⟩ <;> omega
    · omega
  have hk1 : k=1 := by
    have : k=0 ∨ k=1 ∨ k=2 := by omega
    rcases this with rfl|rfl|rfl <;>
      simp only [Nat.mul_zero,Nat.mul_one,Nat.mul_two] at hk <;>
      rcases hr.2.2.2.2.2 with h|⟨_,h⟩ <;> omega
  subst k
  rw [Nat.mul_one] at hk
  have hb : L.b=1 := by
    by_cases ht : 2≤L.b
    · have := Nat.mul_le_mul_right (d-e) ht
      omega
    · have := L.pos
      omega
  rcases hr.2.2.2.2.2 with h|⟨hm,hh⟩
  · omega
  have ho := odd_prime hr.1 hr.2.1
  have hm' := hm.2
  unfold val at hm' hh hval
  rw [hb,Nat.one_mul] at hm' hh
  have h2 : 2 ∣ n-e := by omega
  have := even_small g he h2
  omega

#print axioms clean_rough
#print axioms even_small
#print axioms clean_select
end Erdos460.Acquisition.Affine
