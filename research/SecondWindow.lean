import Init

namespace Erdos460SecondWindow

/-- Offset form of the actual anchored greedy recurrence, restricted to
positive offsets below n. -/
def Greedy (n : Nat) (B : Nat → Prop) : Prop :=
  ∀ d, 0 < d → d < n →
    (B d ↔ Nat.Coprime (n-d) n ∧
      ∀ a, 0 < a → a < d → B a → Nat.Coprime (n-d) (n-a))

/-- Equivalent to anchoring every prime below q (no minimal-divisor
machinery is required by the finite proof). -/
def SmallCovered (n q : Nat) : Prop :=
  ∀ k, 1 < k → k < q → ¬ Nat.Coprime k n

theorem coprime_offset {n a : Nat} (ha : a ≤ n) :
    Nat.Coprime (n-a) n ↔ Nat.Coprime a n := by
  unfold Nat.Coprime
  have h := Nat.gcd_sub_self_right (m := n-a) (n := n) (by omega)
  rw [show n-(n-a) = a by omega] at h
  rw [← h, Nat.gcd_sub_self_left ha, Nat.gcd_comm n a]

theorem eligible_odd {n a : Nat} (hn : n % 2 = 0)
    (hc : Nat.Coprime a n) : a % 2 = 1 := by
  apply Classical.byContradiction
  intro h
  have ha : 2 ∣ a := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  have hnd : 2 ∣ n := Nat.dvd_iff_mod_eq_zero.mpr hn
  have hd := Nat.dvd_gcd ha hnd
  rw [hc.gcd_eq_one] at hd
  exact (by decide : ¬ 2 ∣ 1) hd

/-- On the entire first and second windows through 3q, a conflict
between anchor-eligible marks must come from offset 1. The gcd is
exactly (d-1)/2. No assumption on primality of d or on q is needed. -/
theorem collision_owner_one {n q a d : Nat} (_hq : 3 ≤ q)
    (hn : n % 2 = 0) (hs : SmallCovered n q)
    (ha : 0 < a) (had : a < d) (hdn : d < n) (hdq : d ≤ 3*q)
    (hca : Nat.Coprime (n-a) n) (hcd : Nat.Coprime (n-d) n)
    (hcol : ¬ Nat.Coprime (n-d) (n-a)) :
    a = 1 ∧ d = 2 * (Nat.gcd (n-d) (n-a)) + 1 := by
  let g := Nat.gcd (n-d) (n-a)
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hg1 : 1 < g := by
    unfold Nat.Coprime at hcol
    change g ≠ 1 at hcol
    omega
  have hgd : g ∣ n-d := Nat.gcd_dvd_left _ _
  have hga : g ∣ n-a := Nat.gcd_dvd_right _ _
  have hgn : Nat.Coprime g n := hcd.coprime_dvd_left hgd
  have hgq : q ≤ g := by
    apply Classical.byContradiction
    intro h
    exact hs g hg1 (by omega) hgn
  have hao := eligible_odd hn ((coprime_offset (by omega : a ≤ n)).mp hca)
  have hdo := eligible_odd hn ((coprime_offset (by omega : d ≤ n)).mp hcd)
  have hgo := eligible_odd hn hgn
  have hgap : g ∣ d-a := by
    have h := Nat.dvd_sub hga hgd
    rwa [show (n-a)-(n-d) = d-a by omega] at h
  obtain ⟨k, hk⟩ := hgap
  have hkm : (d-a) % 2 = k % 2 := by rw [hk, Nat.mul_mod, hgo]; simp
  have hkEven : k % 2 = 0 := by omega
  have hkpos : 0 < k := by
    apply Classical.byContradiction
    intro h
    have : k = 0 := by omega
    simp [this] at hk
    omega
  have hklt : k < 3 := by
    apply Classical.byContradiction
    intro h
    have hh : 3*g ≤ g*k := by
      simpa [Nat.mul_comm] using Nat.mul_le_mul_left g (show 3 ≤ k by omega)
    omega
  have hk2 : k = 2 := by omega
  have hgap2 : d-a = 2*g := by simpa [hk2, Nat.mul_comm] using hk
  have haone : a = 1 := by
    apply Classical.byContradiction
    intro h
    have haq : q ≤ a := by
      apply Classical.byContradiction
      intro hh
      exact hs a (by omega) (by omega) ((coprime_offset (by omega : a ≤ n)).mp hca)
    have hag : a = g := by omega
    have hgnDvd : g ∣ n := by
      have h := Nat.dvd_add hga (show g ∣ a by rw [hag]; exact Nat.dvd_refl _)
      rwa [show n-a+a = n by omega] at h
    have hgg := Nat.dvd_gcd (show g ∣ g from Nat.dvd_refl _) hgnDvd
    rw [hgn.gcd_eq_one] at hgg
    have := Nat.le_of_dvd (by decide : 0 < 1) hgg
    omega
  exact ⟨haone, by omega⟩

/-- Exact acceptance: below 3q the anchor and offset one are the
only tests needed. Includes the 3q boundary and strict cutoff. -/
theorem window_iff {n q d : Nat} {B : Nat → Prop}
    (hB : Greedy n B) (hq : 3 ≤ q) (hn : n % 2 = 0)
    (hs : SmallCovered n q) (hd : 1 < d) (hdn : d < n)
    (hdq : d ≤ 3*q) :
    B d ↔ Nat.Coprime (n-d) n ∧ Nat.Coprime (n-d) (n-1) := by
  have hOne : B 1 := by
    apply (hB 1 (by omega) (by omega)).mpr
    constructor
    · exact (coprime_offset (by omega : 1 ≤ n)).mpr (by simp [Nat.Coprime])
    · intro a ha ha1 _
      omega
  constructor
  · intro h
    obtain ⟨hc, hp⟩ := (hB d (by omega) hdn).mp h
    exact ⟨hc, hp 1 (by omega) hd hOne⟩
  · intro ⟨hc, h1⟩
    apply (hB d (by omega) hdn).mpr
    refine ⟨hc, ?_⟩
    intro a ha had hb
    apply Classical.byContradiction
    intro hcol
    have hca := ((hB a ha (by omega)).mp hb).1
    have he := (collision_owner_one hq hn hs ha had hdn hdq hca hc hcol).1
    exact hcol (he ▸ h1)

/-- Exact rejected-eligible offsets through 3q: 2p+1 with p dividing
n-1 and p at least q. The witness p is necessarily prime (see below).
In particular no arbitrary rejection mask is possible on this window. -/
theorem rejection_iff {n q d : Nat} {B : Nat → Prop}
    (hB : Greedy n B) (hq : 3 ≤ q) (hn : n % 2 = 0)
    (hs : SmallCovered n q) (hd : 1 < d) (hdn : d < n)
    (hdq : d ≤ 3*q) (hc : Nat.Coprime (n-d) n) :
    ¬ B d ↔ ∃ p, q ≤ p ∧ d = 2*p+1 ∧ p ∣ n-1 := by
  constructor
  · intro h
    have hcol : ¬ Nat.Coprime (n-d) (n-1) := by
      intro h1
      exact h ((window_iff hB hq hn hs hd hdn hdq).mpr ⟨hc,h1⟩)
    have hca : Nat.Coprime (n-1) n :=
      (coprime_offset (by omega : 1 ≤ n)).mpr (by simp [Nat.Coprime])
    have he := (collision_owner_one hq hn hs (by omega : 0 < 1) hd hdn hdq hca hc hcol).2
    let p := Nat.gcd (n-d) (n-1)
    have hp : p ∣ n-d := Nat.gcd_dvd_left _ _
    have hpn := hc.coprime_dvd_left hp
    have hp1 : 1 < p := by
      unfold Nat.Coprime at hcol
      change p ≠ 1 at hcol
      have hpos : 0 < p := Nat.gcd_pos_of_pos_left _ (by omega)
      omega
    have hpq : q ≤ p := by
      apply Classical.byContradiction
      intro hlt
      exact hs p hp1 (by omega) hpn
    exact ⟨p,hpq,he,Nat.gcd_dvd_right _ _⟩
  · intro ⟨p,hpq,he,hp⟩ hb
    have hc1 := ((window_iff hB hq hn hs hd hdn hdq).mp hb).2
    have hgap : p ∣ d-1 := by
      refine ⟨2, ?_⟩
      omega
    have hpd : p ∣ n-d := by
      have h := Nat.dvd_sub hp hgap
      rwa [show n-1-(d-1) = n-d by omega] at h
    have hh := Nat.dvd_gcd hpd hp
    rw [hc1.gcd_eq_one] at hh
    have := Nat.le_of_dvd (by decide : 0 < 1) hh
    omega

/-- A witness in the second window cannot be composite: every divisor
greater than one equals the witness. This is the elementary definition
of primality, with p ≥ q ≥ 3 supplied separately. -/
theorem witness_prime {n q p : Nat} (_hq : 3 ≤ q)
    (hs : SmallCovered n q) (hpq : q ≤ p) (hbound : 2*p+1 ≤ 3*q)
    (hn : 1 ≤ n) (hpn : p ∣ n-1) :
    ∀ k, k ∣ p → 1 < k → k = p := by
  intro k hk hk1
  have hc : Nat.Coprime (n-1) n := by
    exact (coprime_offset hn).mpr (by simp [Nat.Coprime])
  have hkn := hc.coprime_dvd_left (Nat.dvd_trans hk hpn)
  have hkq : q ≤ k := by
    apply Classical.byContradiction
    intro h
    exact hs k hk1 (by omega) hkn
  obtain ⟨t,ht⟩ := hk
  have ht1 : t = 1 := by
    by_cases h : t = 0
    · simp [h] at ht
      omega
    · apply Classical.byContradiction
      intro hne
      have hle := Nat.mul_le_mul_left k (show 2 ≤ t by omega)
      omega
  simpa [ht1] using ht.symm

/-- Sharp next odd offset: n=14, q=3, d=11. Offset 5 is
anchor-eligible and conflicts, whereas offset one does not. -/
theorem sharp_beyond_window :
    Nat.Coprime (14-5) 14 ∧ Nat.Coprime (14-11) 14 ∧
    Nat.Coprime (14-11) (14-1) ∧
    ¬ Nat.Coprime (14-11) (14-5) := by decide

end Erdos460SecondWindow

#print axioms Erdos460SecondWindow.coprime_offset
#print axioms Erdos460SecondWindow.eligible_odd
#print axioms Erdos460SecondWindow.collision_owner_one
#print axioms Erdos460SecondWindow.window_iff

#print axioms Erdos460SecondWindow.rejection_iff
#print axioms Erdos460SecondWindow.witness_prime
#print axioms Erdos460SecondWindow.sharp_beyond_window
