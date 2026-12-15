import AcquisitionFixedPoint

/-! Masked backward packing for the exact strict anchored scan.
Uses the merged AcquisitionFixedPoint Greedy predicate, not a relaxed ledger.
Finite proof candidate; no assertion about uniform asymptotics. -/

set_option warningAsError true
namespace Erdos460.Acquisition.MaskedBackward

theorem prime_mul_split {q x y : Nat} (hq : Prime q) (hxy : q ∣ x*y) :
    q ∣ x ∨ q ∣ y := by
  obtain ⟨u,v,hu,hv,huv⟩ := Nat.dvd_mul.mp hxy
  have huq : u ∣ q := by
    rw [← huv]
    exact Nat.dvd_mul_right u v
  rcases hq.2 u huq with h1 | h2
  · have hvq : v = q := by simpa [h1] using huv
    rw [hvq] at hv
    exact Or.inr hv
  · rw [h2] at hu
    exact Or.inl hu

/-- A blocker of a backwards translate, with its exact owner deadline. -/
structure Blocker (n b d j : Nat) (S : Nat → Prop) (q c : Nat) : Prop where
  prime : Prime q
  chosen : S c
  earlier : c < b-j*d
  target : q ∣ n-(b-j*d)
  source : q ∣ n-c
  offMask : ¬ q ∣ d
  gapBound : q ≤ b-j*d-c

/-- Every positive rewind along a factor of the selected mark has an
earlier blocker outside the step's prime factors. The inequality is exact
in the strict anchored convention. -/
theorem rewind_blocker {n b d j p : Nat} {S : Nat → Prop}
    (h : Greedy n S) (hb : S b) (hp : Prime p)
    (hpb : p ∣ n-b) (hpd : p ∣ d) (hd : 0 < d)
    (hj : 0 < j) (hfit : j*d ≤ b) :
    ∃ q c, Blocker n b d j S q c := by
  classical
  have hbn := ((h b).mp hb).1
  have hjd : 0 < j*d := Nat.mul_pos hj hd
  have hab : b-j*d < b := by omega
  have hmark : n-(b-j*d) = n-b+j*d := by omega
  have hpa : p ∣ n-(b-j*d) := by
    rw [hmark]
    exact Nat.dvd_add hpb (Nat.dvd_mul_left_of_dvd hpd j)
  have hrejected : ¬ S (b-j*d) := by
    intro ha
    have he := unique_owner h hp ha hb hpa hpb
    omega
  by_cases he : ∃ q c, Prime q ∧ S c ∧ c < b-j*d ∧
      q ∣ n-(b-j*d) ∧ q ∣ n-c
  · obtain ⟨q,c,hq,hsc,hc,hqa,hqc⟩ := he
    have hnd : ¬ q ∣ d := by
      intro hqd
      have hs := Nat.dvd_sub hqa (Nat.dvd_mul_left_of_dvd hqd j)
      rw [show n-(b-j*d)-j*d = n-b by omega] at hs
      exact Nat.not_coprime_of_dvd_of_dvd hq.1 hs hqc
        (((h b).mp hb).2 c (by omega) hsc)
    have hg := Nat.dvd_sub hqc hqa
    rw [show (n-c)-(n-(b-j*d)) = b-j*d-c by omega] at hg
    exact ⟨q,c,⟨hq,hsc,hc,hqa,hqc,hnd,
      Nat.le_of_dvd (by omega : 0 < b-j*d-c) hg⟩⟩
  · exfalso
    apply hrejected
    apply (h (b-j*d)).mpr
    refine ⟨by omega,?_⟩
    intro c hc hsc
    apply (coprime_iff_no_common_prime (by omega : 0 < n-(b-j*d))).mpr
    intro q hq hqa hqc
    exact he ⟨q,c,hq,hsc,hc,hqa,hqc⟩

/-- The separation proof needs only the mask on the index difference. -/
theorem rewind_separation {n b d j k q : Nat}
    (hbn : b ≤ n) (hjk : j < k)
    (hfitj : j*d ≤ b) (hfitk : k*d ≤ b)
    (hmask : k-j ∣ d)
    (hq : Prime q) (hnd : ¬ q ∣ d)
    (hqj : q ∣ n-(b-j*d)) (hqk : q ∣ n-(b-k*d)) : False := by
  have hs : j*d+(k-j)*d = k*d := by
    rw [← Nat.add_mul, show j+(k-j)=k by omega]
  have hdiff := Nat.dvd_sub hqk hqj
  rw [show (n-(b-k*d))-(n-(b-j*d)) = (k-j)*d by omega] at hdiff
  rcases prime_mul_split hq hdiff with hleft | hright
  · exact hnd (Nat.dvd_trans hleft hmask)
  · exact hnd hright

/-- The backward strip packs t *distinct primes*, not distinct owners.
The mask condition is equivalent to lcm(1,...,t) dividing d. -/
theorem masked_backward_packing {n b d t p : Nat} {S : Nat → Prop}
    (h : Greedy n S) (hb : S b) (hp : Prime p)
    (hpb : p ∣ n-b) (hpd : p ∣ d) (hd : 0 < d)
    (hfit : t*d ≤ b)
    (hmask : ∀ r : Nat, 0 < r → r ≤ t → r ∣ d) :
    ∃ q c : Fin t → Nat,
      (∀ i, Blocker n b d (i.val+1) S (q i) (c i)) ∧
      (∀ i, t < q i) ∧
      (∀ i k, q i = q k → i = k) := by
  classical
  have hbn := ((h b).mp hb).1
  have hfitI (i : Fin t) : (i.val+1)*d ≤ b :=
    Nat.le_trans (Nat.mul_le_mul_right d (by omega : i.val+1 ≤ t)) hfit
  have hW (i : Fin t) : ∃ q c, Blocker n b d (i.val+1) S q c :=
    rewind_blocker h hb hp hpb hpd hd (by omega) (hfitI i)
  let q : Fin t → Nat := fun i => Classical.choose (hW i)
  let c : Fin t → Nat := fun i => Classical.choose (Classical.choose_spec (hW i))
  have hw (i : Fin t) : Blocker n b d (i.val+1) S (q i) (c i) :=
    Classical.choose_spec (Classical.choose_spec (hW i))
  have hsep {i k : Fin t} (hik : i.val < k.val) (he : q i = q k) : False := by
    have hqk := (hw k).target
    rw [← he] at hqk
    exact rewind_separation (n:=n) (b:=b) (d:=d)
      (j:=i.val+1) (k:=k.val+1) (q:=q i)
      (by omega) (by omega) (hfitI i) (hfitI k)
      (hmask _ (by omega) (by omega))
      (hw i).prime (hw i).offMask (hw i).target hqk
  refine ⟨q,c,hw,?_,?_⟩
  · intro i
    have hpos := (hw i).prime.1
    by_cases hle : q i ≤ t
    · exact False.elim ((hw i).offMask (hmask _ (by omega) hle))
    · omega
  · intro i k he
    apply Fin.ext
    by_cases hik : i.val < k.val
    · exact False.elim (hsep hik he)
    · by_cases hki : k.val < i.val
      · exact False.elim (hsep hki he.symm)
      · omega

/-- Boundary: a nonempty rewind strip cannot reach offset zero. -/
theorem rewind_cannot_reach_anchor {n b d t p : Nat} {S : Nat → Prop}
    (h : Greedy n S) (hb : S b) (hp : Prime p)
    (hpb : p ∣ n-b) (hpd : p ∣ d) (hd : 0 < d)
    (ht : 0 < t) : t*d ≠ b := by
  intro he
  obtain ⟨q,c,hc⟩ := rewind_blocker h hb hp hpb hpd hd ht (by omega : t*d ≤ b)
  have hlt := hc.earlier
  omega

/-- Local exclusion: a rewind cannot land in the initial masked band.
For j = floor(b/d) this is a residue obstruction on a delayed owner. -/
theorem rewind_mask_slack {n b d j p r : Nat} {S : Nat → Prop}
    (h : Greedy n S) (hb : S b) (hp : Prime p)
    (hpb : p ∣ n-b) (hpd : p ∣ d) (hd : 0 < d)
    (hj : 0 < j) (hfit : j*d ≤ b)
    (hmask : ∀ k : Nat, 0 < k → k ≤ r → k ∣ d) :
    r < b-j*d := by
  obtain ⟨q,c,hc⟩ := rewind_blocker h hb hp hpb hpd hd hj hfit
  have hq : r < q := by
    by_cases hle : q ≤ r
    · exact False.elim (hc.offMask (hmask q (by have := hc.prime.1; omega) hle))
    · omega
  have hgap := hc.gapBound
  omega

-- Numerical incidence fixtures, NOT standalone certificates of the greedy scan.
-- The independent checker proves the complete scan histories computationally.
example : 3 ∣ 21 ∧ 5 ∣ 35 ∧ 3 ∣ 39 ∧ 5 ∣ 40 ∧ ¬ 3 ∣ 14 ∧ ¬ 5 ∣ 14 := by decide
example : 3 ∣ 21 ∧ 5 ∣ 35 ∧ 3 ∣ 45 ∧ 5 ∣ 45 ∧ ¬ 3 ∣ 14 ∧ ¬ 5 ∣ 14 := by decide
example : 2 ∣ 12 ∧ 2 ∣ 18 ∧ 5 ∣ 15 ∧ ¬ 2 ∣ 3 := by decide

#print axioms prime_mul_split
#print axioms rewind_blocker
#print axioms rewind_separation
#print axioms masked_backward_packing
#print axioms rewind_cannot_reach_anchor
#print axioms rewind_mask_slack

end Erdos460.Acquisition.MaskedBackward
