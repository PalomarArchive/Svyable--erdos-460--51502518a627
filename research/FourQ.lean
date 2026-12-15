import SecondWindow

/-!
# Third-window arithmetic: exact blockers through four times the missing-prime threshold

This is a finite theorem about the *actual anchored greedy offset recurrence*,
independent of sieve or density assertions. With n even, all offsets 1<a<q
anchor-blocked, and d<=4q, every collision is a two-step prime-sized gap.
The only possible earlier positive owners are offset 1 and anchor-eligible
offsets a in [q,2q), which are forced accepted. Thus the rejection test
on the third window contains no recursive selection predicate on the RHS.
-/

set_option warningAsError true

namespace Erdos460FourQ

open Erdos460SecondWindow

/-- The complete list of possible positive blocking owners through 4q. -/
def EarlyOwner (n q a : Nat) : Prop :=
  a = 1 ∨ (q ≤ a ∧ a < 2*q ∧ Nat.Coprime a n)

/-- The first positive offset is unconditionally selected. -/
private theorem one_selected {n : Nat} {B : Nat → Prop}
    (hB : Greedy n B) (hn : 2 < n) : B 1 := by
  apply (hB 1 (by omega) (by omega)).mpr
  constructor
  · exact (coprime_offset (by omega : 1 ≤ n)).mpr (by simp [Nat.Coprime])
  · intro a ha ha1 _
    omega

/-- Every eligible collision below 4q has a gap exactly twice its common gcd.
The gcd is >=q and <2q, regardless of the earlier selected owner's identity. -/
theorem collision_two_gap {n q a d : Nat}
    (_hq : 3 ≤ q) (hn : n % 2 = 0) (hs : SmallCovered n q)
    (ha : 0 < a) (had : a < d) (hdn : d < n) (hdq : d ≤ 4*q)
    (hca : Nat.Coprime (n-a) n) (hcd : Nat.Coprime (n-d) n)
    (hcol : ¬ Nat.Coprime (n-d) (n-a)) :
    ∃ g, q ≤ g ∧ g ∣ n-a ∧ g ∣ n-d ∧ d = a+2*g ∧ g < 2*q := by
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
  obtain ⟨k,hk⟩ := hgap
  have hkm : (d-a) % 2 = k % 2 := by rw [hk, Nat.mul_mod, hgo]; simp
  have hkEven : k % 2 = 0 := by omega
  have hkpos : 0 < k := by
    apply Classical.byContradiction
    intro h
    have : k = 0 := by omega
    simp [this] at hk
    omega
  have hklt : k < 4 := by
    apply Classical.byContradiction
    intro h
    have hh : 4*g ≤ g*k := by
      simpa [Nat.mul_comm] using Nat.mul_le_mul_left g (show 4 ≤ k by omega)
    omega
  have hk2 : k = 2 := by omega
  have hgap2 : d-a = 2*g := by simpa [hk2, Nat.mul_comm] using hk
  exact ⟨g, hgq, hga, hgd, by omega, by omega⟩

private theorem collision_owner_early {n q a d g : Nat}
    (_hq : 3 ≤ q) (hn : n % 2 = 0) (hs : SmallCovered n q)
    (ha : 0 < a) (_had : a < d) (hdn : d < n) (hdq : d ≤ 4*q)
    (hca : Nat.Coprime (n-a) n) (hgq : q ≤ g) (hgap : d = a+2*g) :
    EarlyOwner n q a := by
  by_cases haone : a = 1
  · exact Or.inl haone
  · right
    have hcop : Nat.Coprime a n :=
      (coprime_offset (by omega : a ≤ n)).mp hca
    have haq : q ≤ a := by
      apply Classical.byContradiction
      intro h
      exact hs a (by omega) (by omega) hcop
    have haodd := eligible_odd hn hcop
    exact ⟨haq, by omega, hcop⟩

private theorem early_owner_selected {n q a d : Nat} {B : Nat → Prop}
    (hB : Greedy n B) (hq : 3 ≤ q) (hn : n % 2 = 0)
    (hs : SmallCovered n q) (he : EarlyOwner n q a)
    (had : a < d) (hdn : d < n) : B a := by
  rcases he with haone | ⟨haq, halt, hcop⟩
  · simpa [haone] using (one_selected hB (by omega : 2 < n))
  · have hca : Nat.Coprime (n-a) n :=
      (coprime_offset (by omega : a ≤ n)).mpr hcop
    apply Classical.byContradiction
    intro hnot
    obtain ⟨p, hpq, heq, _⟩ :=
      (rejection_iff hB hq hn hs (by omega : 1 < a)
        (by omega : a < n) (by omega : a ≤ 3*q) hca).mp hnot
    omega

/-- Exact *nonrecursive* rejection criterion throughout the first three
windows, inclusive of d=4q, for anchor-eligible offsets d.
Every blocking owner is already forced by the first-window scan. -/
theorem four_window_rejection_iff {n q d : Nat} {B : Nat → Prop}
    (hB : Greedy n B) (hq : 3 ≤ q) (hn : n % 2 = 0)
    (hs : SmallCovered n q) (hd : 1 < d) (hdn : d < n)
    (hdq : d ≤ 4*q) (hc : Nat.Coprime (n-d) n) :
    ¬ B d ↔ ∃ a g, EarlyOwner n q a ∧ 0 < a ∧ a < d ∧
      q ≤ g ∧ g ∣ n-a ∧ d = a+2*g := by
  constructor
  · intro hnot
    have hconf : ∃ a, 0 < a ∧ a < d ∧ B a ∧
        ¬ Nat.Coprime (n-d) (n-a) := by
      apply Classical.byContradiction
      intro hno
      have hprev : ∀ a, 0 < a → a < d → B a →
          Nat.Coprime (n-d) (n-a) := by
        intro a ha had hb
        apply Classical.byContradiction
        intro hcol
        exact hno ⟨a, ha, had, hb, hcol⟩
      exact hnot ((hB d (by omega) hdn).mpr ⟨hc, hprev⟩)
    obtain ⟨a, ha, had, hb, hcol⟩ := hconf
    have hca : Nat.Coprime (n-a) n :=
      ((hB a ha (by omega)).mp hb).1
    obtain ⟨g, hgq, hga, _, hgap, _⟩ :=
      collision_two_gap hq hn hs ha had hdn hdq hca hc hcol
    exact ⟨a, g, collision_owner_early hq hn hs ha had hdn hdq
      hca hgq hgap, ha, had, hgq, hga, hgap⟩
  · rintro ⟨a,g,hea,ha,had,hgq,hga,hgap⟩ hb
    have hsel : B a := early_owner_selected hB hq hn hs hea had hdn
    have hpair : Nat.Coprime (n-d) (n-a) :=
      ((hB d (by omega) hdn).mp hb).2 a ha had hsel
    have hgd : g ∣ n-d := by
      have hg2 : g ∣ 2*g := ⟨2, by omega⟩
      have hh := Nat.dvd_sub hga hg2
      rwa [show n-a-2*g = n-d by omega] at hh
    have hdg : g ∣ Nat.gcd (n-d) (n-a) := Nat.dvd_gcd hgd hga
    rw [hpair.gcd_eq_one] at hdg
    have hle : g ≤ 1 := Nat.le_of_dvd (by decide : 0 < 1) hdg
    omega

/-- The four-q cutoff is sharp: at n=16, q=3, d=13=4q+1,
owner 1 blocks via 3 even though no allowed two-step owner certificate exists.
The obstruction is the next even multiple, d-1=4*3. -/
theorem sharp_fourq_cutoff :
    Nat.Coprime (16-13) 16 ∧
    ¬ Nat.Coprime (16-13) (16-1) ∧
    ¬ (∃ a g, EarlyOwner 16 3 a ∧ 0 < a ∧ a < 13 ∧
       3 ≤ g ∧ g ∣ 16-a ∧ 13 = a+2*g) := by
  refine ⟨by decide, by decide, ?_⟩
  rintro ⟨a,g,hown,ha,had,hg,hga,hgap⟩
  have hacases : a = 1 ∨ a = 3 ∨ a = 5 := by
    rcases hown with h | ⟨hlo,hhi,hcop⟩
    · exact Or.inl h
    · have hodd := eligible_odd (by decide : 16 % 2 = 0) hcop
      omega
  rcases hacases with h | h | h
  · have he : g = 6 := by omega
    subst a
    subst g
    exact (by decide : ¬ 6 ∣ 15) hga
  · have he : g = 5 := by omega
    subst a
    subst g
    exact (by decide : ¬ 5 ∣ 13) hga
  · have he : g = 4 := by omega
    subst a
    subst g
    exact (by decide : ¬ 4 ∣ 11) hga

/-- The new owner mechanism is real immediately above 3q:
n=14, q=3, d=11 is blocked by owner a=5 and common prime g=3,
not by owner 1. -/
theorem first_new_owner_example :
    EarlyOwner 14 3 5 ∧
    Nat.Coprime (14-11) 14 ∧
    Nat.Coprime (14-11) (14-1) ∧
    ¬ Nat.Coprime (14-11) (14-5) ∧
    11 = 5+2*3 := by
  unfold EarlyOwner
  decide

#print axioms collision_two_gap
#print axioms four_window_rejection_iff
#print axioms first_new_owner_example
#print axioms sharp_fourq_cutoff

end Erdos460FourQ
