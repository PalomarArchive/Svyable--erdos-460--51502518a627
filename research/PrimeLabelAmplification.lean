import research.AcquisitionFixedPoint

/-! Distinct prime labels on the same pair of translated offsets.
   No claim of full divergence. -/
namespace Erdos460.PrimeLabelAmplification
open Erdos460.Acquisition

theorem prime_coprime {p q : Nat} (hp : Prime p) (hq : Prime q)
    (hne : p ≠ q) : Nat.Coprime p q := by
  have hpp := hp.1
  apply (coprime_iff_no_common_prime (show 0 < p by omega)).mpr
  intro t ht htp htq
  have h1 := hp.2 t htp
  have h2 := hq.2 t htq
  have htt := ht.1
  omega

theorem common_gap {n d e p : Nat} (hde : d < e) (hen : e < n)
    (hd : p ∣ n-d) (he : p ∣ n-e) : p ∣ e-d := by
  have h := Nat.dvd_sub hd he
  rwa [show n-d-(n-e) = e-d by omega] at h

/-- Three distinct common prime labels force a product-sized gap. -/
theorem triple_gap {n d e p q r L : Nat}
    (hde : d < e) (hen : e < n)
    (hp : Prime p) (hq : Prime q) (hr : Prime r)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hlp : L ≤ p) (hlq : L ≤ q) (hlr : L ≤ r)
    (hpd : p ∣ n-d) (hpe : p ∣ n-e)
    (hqd : q ∣ n-d) (hqe : q ∣ n-e)
    (hrd : r ∣ n-d) (hre : r ∣ n-e) :
    L*L*L ≤ e-d := by
  have hp' := common_gap hde hen hpd hpe
  have hq' := common_gap hde hen hqd hqe
  have hr' := common_gap hde hen hrd hre
  have hpq' := (prime_coprime hp hq hpq).mul_dvd_of_dvd_of_dvd hp' hq'
  have hc : Nat.Coprime (p*q) r :=
    Nat.Coprime.mul_left (prime_coprime hp hr hpr) (prime_coprime hq hr hqr)
  have hprod := hc.mul_dvd_of_dvd_of_dvd hpq' hr'
  exact Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul hlp hlq) hlr)
    (Nat.le_of_dvd (by omega) hprod)

/-- On a window shorter than the cube of the prime floor, the
prime-labelled row codegree is at most two (expressed without finite sets). -/
theorem window_excludes_three {n d e p q r D W L : Nat}
    (hd : D ≤ d) (hde : d < e) (he : e < D+W) (hen : e < n)
    (hw : W ≤ L*L*L)
    (hp : Prime p) (hq : Prime q) (hr : Prime r)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hlp : L ≤ p) (hlq : L ≤ q) (hlr : L ≤ r)
    (hpd : p ∣ n-d) (hpe : p ∣ n-e)
    (hqd : q ∣ n-d) (hqe : q ∣ n-e)
    (hrd : r ∣ n-d) (hre : r ∣ n-e) : False := by
  have h := triple_gap hde hen hp hq hr hpq hpr hqr hlp hlq hlr
    hpd hpe hqd hqe hrd hre
  omega

/-- The rough screen itself suffices across ALL positive scales:
if the larger offset is at most each shared prime cubed, three
distinct shared prime labels are impossible. -/
theorem rough_pair_excludes_three {n d e p q r : Nat}
    (hd : 0 < d) (hde : d < e) (hen : e < n)
    (hp : Prime p) (hq : Prime q) (hr : Prime r)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hep : e ≤ p*p*p) (heq : e ≤ q*q*q) (her : e ≤ r*r*r)
    (hpd : p ∣ n-d) (hpe : p ∣ n-e)
    (hqd : q ∣ n-d) (hqe : q ∣ n-e)
    (hrd : r ∣ n-d) (hre : r ∣ n-e) : False := by
  have close (L : Nat) (hlp : L ≤ p) (hlq : L ≤ q) (hlr : L ≤ r)
      (hL : e ≤ L*L*L) : False := by
    have h := triple_gap hde hen hp hq hr hpq hpr hqr hlp hlq hlr
      hpd hpe hqd hqe hrd hre
    omega
  by_cases hpq' : p ≤ q
  · by_cases hpr' : p ≤ r
    · exact close p (Nat.le_refl _) hpq' hpr' hep
    · exact close r (by omega) (by omega) (Nat.le_refl _) her
  · by_cases hqr' : q ≤ r
    · exact close q (by omega) (Nat.le_refl _) hqr' heq
    · exact close r (by omega) (by omega) (Nat.le_refl _) her

/-- A shared prime label is owned by one actual selected offset;
multiplicity across owners cannot be manufactured by copying a label. -/
theorem label_owner_unique {n p a b : Nat} {S : Nat → Prop}
    (hs : Greedy n S) (hp : Prime p) (ha : S a) (hb : S b)
    (hpa : p ∣ n-a) (hpb : p ∣ n-b) : a = b :=
  unique_owner hs hp ha hb hpa hpb

#print axioms prime_coprime
#print axioms common_gap
#print axioms triple_gap
#print axioms window_excludes_three
#print axioms rough_pair_excludes_three
#print axioms label_owner_unique
end Erdos460.PrimeLabelAmplification
