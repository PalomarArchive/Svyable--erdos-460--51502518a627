import AcquisitionFixedPoint

namespace Erdos460.QuarterFanout
open Erdos460.Acquisition

theorem incidence_residue {n a p : Nat} (ha : a≤n) :
    p∣n-a ↔ n%p=a%p := by
  constructor
  · rintro ⟨k,hk⟩
    have hn : n=a+p*k := by omega
    rw [hn,Nat.add_mul_mod_self_left]
  · intro h
    have hn := Nat.mod_add_div n p
    have hb := Nat.mod_add_div a p
    have he : n-a=p*(n/p-a/p) := by
      rw [Nat.mul_sub_left_distrib]
      omega
    exact ⟨_,he⟩

theorem common_prime {n a d : Nat} (had : a<d) (hd : d<n)
    (hc : ¬Nat.Coprime (n-d) (n-a)) :
    ∃ q, Prime q ∧ q∣n-d ∧ q∣n-a ∧ q≤d-a := by
  have hex : ∃ q, Prime q ∧ q∣n-d ∧ q∣n-a := by
    by_cases h : ∃ q, Prime q ∧ q∣n-d ∧ q∣n-a
    · exact h
    · exact False.elim (hc ((coprime_iff_no_common_prime (by omega : 0<n-d)).mpr
        (fun q hp hqd hqa => h ⟨q,hp,hqd,hqa⟩)))
  obtain ⟨q,hq,hqd,hqa⟩ := hex
  have hg := Nat.dvd_sub hqa hqd
  rw [show n-a-(n-d)=d-a by omega] at hg
  exact ⟨q,hq,hqd,hqa,Nat.le_of_dvd (by omega) hg⟩

theorem anchor_coprime_odd {n a : Nat} (hn : 2∣n) (ha : a<n)
    (hc : Nat.Coprime (n-a) n) : a%2=1 := by
  have hnn := Nat.mod_eq_zero_of_dvd hn
  by_cases he : a%2=0
  · have heq : n%2=a%2 := by omega
    have hdiv := (incidence_residue (p:=2) (by omega : a≤n)).mpr heq
    exact False.elim (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) hdiv hn hc)
  · have := Nat.mod_lt a (by decide : 0<2)
    omega

theorem selected_coprime_anchor {n a : Nat} {S : Nat→Prop} (hg : Greedy n S)
    (ha : 0<a) (hs : S a) : Nat.Coprime (n-a) n := by
  have hd := (hg a).mp hs
  simpa using hd.2 0 ha (greedy_zero hg (by omega))

theorem even_gap_dvd {n a d q : Nat} (hn : 2∣n)
    (had : a<d) (hd : d<n)
    (haC : Nat.Coprime (n-a) n) (hdC : Nat.Coprime (n-d) n)
    (_hq : Prime q) (hqa : q∣n-a) (hqd : q∣n-d) : 2*q∣d-a := by
  have haodd := anchor_coprime_odd hn (by omega : a<n) haC
  have hdodd := anchor_coprime_odd hn hd hdC
  have he : 2∣d-a := (incidence_residue (p:=2) (by omega : a≤d)).mpr (by omega)
  have hg := Nat.dvd_sub hqa hqd
  rw [show n-a-(n-d)=d-a by omega] at hg
  have hc : Nat.Coprime 2 q := by
    apply (coprime_iff_no_common_prime (by decide : 0<2)).mpr
    intro t ht ht2 htq
    have htle := Nat.le_of_dvd (by decide : 0<2) ht2
    have ht' := ht.1
    have heq : t=2 := by omega
    subst t
    exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2)
      (Nat.dvd_trans htq hqd) hn hdC
  exact hc.mul_dvd_of_dvd_of_dvd he hg

/-- Fixed prefix sanity check, including the anchor. No factor larger
than the positive gap can affect a collision. -/
theorem prefix_residue_collision {n m D a d : Nat} (hn : D<n) (hm : D<m)
    (had : a<d) (hd : d≤D)
    (hres : ∀ q, Prime q → q≤D → n%q=m%q) :
    Nat.Coprime (n-d) (n-a) ↔ Nat.Coprime (m-d) (m-a) := by
  constructor
  · intro hc
    by_cases hbad : Nat.Coprime (m-d) (m-a)
    · exact hbad
    · exfalso
      obtain ⟨q,hq,hqd,hqa,hgap⟩ := common_prime had (by omega : d<m) hbad
      have h := hres q hq (by omega)
      have hnd := (incidence_residue (p:=q) (by omega : d≤n)).mpr
        (h.trans ((incidence_residue (p:=q) (by omega : d≤m)).mp hqd))
      have hna := (incidence_residue (p:=q) (by omega : a≤n)).mpr
        (h.trans ((incidence_residue (p:=q) (by omega : a≤m)).mp hqa))
      exact Nat.not_coprime_of_dvd_of_dvd hq.1 hnd hna hc
  · intro hc
    by_cases hbad : Nat.Coprime (n-d) (n-a)
    · exact hbad
    · exfalso
      obtain ⟨q,hq,hqd,hqa,hgap⟩ := common_prime had (by omega : d<n) hbad
      have h := (hres q hq (by omega)).symm
      have hmd := (incidence_residue (p:=q) (by omega : d≤m)).mpr
        (h.trans ((incidence_residue (p:=q) (by omega : d≤n)).mp hqd))
      have hma := (incidence_residue (p:=q) (by omega : a≤m)).mpr
        (h.trans ((incidence_residue (p:=q) (by omega : a≤n)).mp hqa))
      exact Nat.not_coprime_of_dvd_of_dvd hq.1 hmd hma hc


theorem prefix_residue_eq {n m D : Nat} {S T : Nat→Prop}
    (hg : Greedy n S) (ht : Greedy m T) (hn : D<n) (hm : D<m)
    (hres : ∀ q, Prime q → q≤D → n%q=m%q) :
    ∀ d, d≤D → (S d ↔ T d) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro hd
    rw [hg d,ht d]
    constructor
    · rintro ⟨_,h⟩
      refine ⟨by omega,?_⟩
      intro a ha hT
      exact (prefix_residue_collision hn hm ha hd hres).mp
        (h a ha ((ih a ha (by omega)).mpr hT))
    · rintro ⟨_,h⟩
      refine ⟨by omega,?_⟩
      intro a ha hS
      exact (prefix_residue_collision hn hm ha hd hres).mpr
        (h a ha ((ih a ha (by omega)).mp hS))

/-- The owner is genuinely selected if its only collision-capable
prime divisors exceed half its offset; the anchor is checked separately. -/
theorem forced_owner {n b : Nat} {S : Nat→Prop}
    (hg : Greedy n S) (hn : 2∣n) (_hb : 0<b) (hbn : b<n)
    (hC : Nat.Coprime (n-b) n)
    (hlarge : ∀ q, Prime q → q≤b → q∣n-b → b<2*q) : S b := by
  apply (hg b).mpr
  refine ⟨hbn,?_⟩
  intro a ha hS
  by_cases h0 : a=0
  · simpa [h0] using hC
  · by_cases hc : Nat.Coprime (n-b) (n-a)
    · exact hc
    · obtain ⟨q,hq,hqb,hqa,hgap⟩ := common_prime ha hbn hc
      have hg' := even_gap_dvd hn ha hbn
        (selected_coprime_anchor hg (by omega) hS) hC hq hqa hqb
      have hle := Nat.le_of_dvd (by omega : 0<b-a) hg'
      have h := hlarge q hq (by omega) hqb
      omega

/-- If the only small prime in the target mark is q and b<2q,
the only possible positive selected blocker is b, not a fake choice. -/
theorem unique_target_blocker {n b q a : Nat} {S : Nat→Prop}
    (hg : Greedy n S) (hn : 2∣n) (_hb : 0<b)
    (ha : a=b+2*q) (han : a<n) (hsmall : b<2*q)
    (hC : Nat.Coprime (n-a) n)
    (honly : ∀ p, Prime p → p≤a → p∣n-a → p=q)
    {c : Nat} (hc : c<a) (hS : S c)
    (hbad : ¬Nat.Coprime (n-a) (n-c)) : c=b := by
  have hc0 : c≠0 := by intro he; subst c; exact hbad (by simpa using hC)
  obtain ⟨p,hp,hpa,hpc,hgap⟩ := common_prime hc han hbad
  have he := honly p hp (by omega) hpa
  subst p
  have hd := even_gap_dvd hn hc han
    (selected_coprime_anchor hg (by omega) hS) hC hp hpc hpa
  obtain ⟨k,hk⟩ := hd
  have hk1 : k=1 := by
    by_cases h0 : k=0
    · simp [h0] at hk
      omega
    · by_cases h1 : k=1
      · exact h1
      · have hle := Nat.mul_le_mul_left (2*q) (show 2≤k by omega)
        rw [show 2*q*2=4*q by omega] at hle
        omega
  simp [hk1] at hk
  omega

theorem target_rejected {n b q a : Nat} {S : Nat→Prop}
    (hg : Greedy n S) (hb : S b) (hq : Prime q) (ha : a=b+2*q)
    (han : a<n) (hqa : q∣n-a) : ¬S a := by
  intro hS
  have hqb : q∣n-b := by
    rw [show n-b=n-a+2*q by omega]
    exact Nat.dvd_add hqa (Nat.dvd_mul_left _ _)
  have hlt : b<a := by have := hq.1; omega
  exact Nat.not_coprime_of_dvd_of_dvd hq.1 hqa hqb (((hg a).mp hS).2 b hlt hb)

theorem target_forced_after_deletion {n b q a : Nat} {S : Nat→Prop}
    (hg : Greedy n S) (hn : 2∣n) (hb : 0<b)
    (ha : a=b+2*q) (han : a<n) (hsmall : b<2*q)
    (hC : Nat.Coprime (n-a) n)
    (honly : ∀ p, Prime p → p≤a → p∣n-a → p=q)
    (hdel : ¬S b) : S a := by
  apply (hg a).mpr
  refine ⟨han,?_⟩
  intro c hc hS
  by_cases hbad : Nat.Coprime (n-a) (n-c)
  · exact hbad
  · have he := unique_target_blocker hg hn hb ha han hsmall hC honly hc hS hbad
    exact False.elim (hdel (he ▸ hS))

/-- Quarter-rough geometry requires no distribution assumption. -/
theorem target_quarter_rough {n b q a : Nat}
    (ha : a=b+2*q) (hsmall : b<2*q)
    (honly : ∀ p, Prime p → p≤a → p∣n-a → p=q) :
    ∀ p, Prime p → p∣n-a → a<4*p := by
  intro p hp hpd
  by_cases h : p≤a
  · have he := honly p hp h hpd
    omega
  · omega

/-- Bundle the exact arithmetic certificate. Unlike an arbitrary
blocker assignment, this proves actual acceptance, actual rejection,
uniqueness of the earlier selected blocker, and forced acceptance
at a second endpoint after that blocker has been removed. -/
theorem fanout_certificate {n m D b : Nat} {S T : Nat→Prop}
    (hg : Greedy n S) (ht : Greedy m T)
    (hn : 2∣n) (hm : 2∣m) (hb : 0<b) (hbD : b≤D)
    (hDn : D<n) (hDm : D<m)
    (hbc : Nat.Coprime (n-b) n) (hdel : ¬T b)
    (hlarge : ∀ q, Prime q → q≤b → q∣n-b → b<2*q)
    (Q : List Nat)
    (hQ : ∀ q∈Q, Prime q ∧ b<2*q ∧ b+2*q≤D ∧
      q∣n-(b+2*q) ∧ Nat.Coprime (n-(b+2*q)) n ∧
      Nat.Coprime (m-(b+2*q)) m ∧
      (∀ p, Prime p → p≤b+2*q → p∣n-(b+2*q) → p=q) ∧
      (∀ p, Prime p → p≤b+2*q → p∣m-(b+2*q) → p=q)) :
    S b ∧ ∀ q∈Q,
      ¬S (b+2*q) ∧ T (b+2*q) ∧
      (∀ p, Prime p → p∣n-(b+2*q) → b+2*q<4*p) ∧
      (∀ c, c<b+2*q → S c →
        ¬Nat.Coprime (n-(b+2*q)) (n-c) → c=b) := by
  have hS := forced_owner hg hn hb (by omega) hbc hlarge
  refine ⟨hS,?_⟩
  intro q hmem
  obtain ⟨hq,hbq,haD,hqa,hCn,hCm,honlyn,honlym⟩ := hQ q hmem
  exact ⟨target_rejected hg hS hq rfl (by omega) hqa,
    target_forced_after_deletion ht hm hb rfl (by omega) hbq hCm honlym hdel,
    target_quarter_rough rfl hbq honlyn,
    fun c hc hSc hbad => unique_target_blocker hg hn hb rfl
      (by omega) hbq hCn honlyn hc hSc hbad⟩

/-- Executable strict anchored prefix. Verified independently of the
closed-form construction, even for the large CRT endpoints. -/
def scanPrefix (n : Nat) : Nat→List Nat
  | 0 => [0]
  | d+1 =>
    let xs := scanPrefix n d
    if xs.all (fun a => decide (Nat.Coprime (n-(d+1)) (n-a))) then
      xs++[d+1] else xs

theorem scan_inside (n D : Nat) : ∀ a∈scanPrefix n D, a≤D := by
  induction D with
  | zero => simp [scanPrefix]
  | succ D ih =>
    intro a ha
    rw [scanPrefix] at ha
    split at ha
    · rcases List.mem_append.mp ha with h|h
      · have := ih a h
        omega
      · have := List.mem_singleton.mp h
        omega
    · have := ih a ha
      omega

theorem scan_correct {n D : Nat} {S : Nat→Prop} (hg : Greedy n S) (hD : D<n) :
    ∀ a, a≤D → (a∈scanPrefix n D ↔ S a) := by
  induction D with
  | zero =>
    intro a ha
    have h : a=0 := by omega
    subst a
    simp [scanPrefix,greedy_zero hg hD]
  | succ D ih =>
    have hspec : (scanPrefix n D).all
        (fun a => decide (Nat.Coprime (n-(D+1)) (n-a))) = true ↔ S (D+1) := by
      rw [List.all_eq_true,hg (D+1)]
      constructor
      · intro h
        refine ⟨hD,?_⟩
        intro b hb hS
        exact of_decide_eq_true (h b ((ih (by omega) b (by omega)).mpr hS))
      · rintro ⟨_,h⟩ b hb
        have hle := scan_inside n D b hb
        exact decide_eq_true (h b (by omega) ((ih (by omega) b hle).mp hb))
    intro a ha
    by_cases he : a=D+1
    · subst a
      have hnot : D+1∉scanPrefix n D := fun h => by
        have := scan_inside n D (D+1) h
        omega
      rw [scanPrefix]
      split
      · rename_i h
        exact ⟨fun _ => hspec.mp h,fun _ => List.mem_append.mpr
          (Or.inr (List.mem_singleton.mpr rfl))⟩
      · rename_i h
        exact ⟨fun hmem => False.elim (hnot hmem),fun hs => False.elim (h (hspec.mpr hs))⟩
    · have hle : a≤D := by omega
      rw [scanPrefix]
      split
      · rw [List.mem_append,List.mem_singleton,or_iff_left he]
        exact ih (by omega) a hle
      · exact ih (by omega) a hle

def oldN : Nat := 39666130019598707786841932134385868
def newN : Nat := 25098191437967563766120634894843678

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness_old :
    scanPrefix oldN 89=[0,1,5,7,11,13,17,25,31,49,55] := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness_new :
    scanPrefix newN 89=[0,1,5,7,11,13,17,25,49,55,65,77,89] := by decide

theorem witness_gain :
    445445 < 31 * 17643 := by decide

/-- All nonunit divisors up to the prefix bound, not just primes. -/
def smallDivisors (n a D : Nat) : List Nat :=
  (List.range (D+1)).filter (fun p => decide (1<p ∧ p∣n-a))

theorem smallDivisors_spec {n a D p : Nat} :
    p∈smallDivisors n a D ↔ p≤D ∧ 1<p ∧ p∣n-a := by
  simp only [smallDivisors,List.mem_filter,List.mem_range,decide_eq_true_eq]
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness_small_divisors :
    smallDivisors oldN 65 89=[17] ∧
    smallDivisors oldN 77 89=[23] ∧
    smallDivisors oldN 89 89=[29] ∧
    smallDivisors newN 65 89=[17] ∧
    smallDivisors newN 77 89=[23] ∧
    smallDivisors newN 89 89=[29] := by decide

/-- The concrete three rows really are quarter-rough, including all
prime factors larger than the displayed prefix. -/
theorem witness_quarter_rough (a : Nat) (ha : a∈[65,77,89]) :
    ∀ p, Prime p → p∣oldN-a → a<4*p := by
  intro p hp hpd
  by_cases h : p≤a
  · have hcases : a=65 ∨ a=77 ∨ a=89 := by simpa using ha
    rcases hcases with rfl|rfl|rfl
    · have hm := (smallDivisors_spec (D:=89)).mpr ⟨by omega,hp.1,hpd⟩
      rw [witness_small_divisors.1] at hm
      have he := List.mem_singleton.mp hm
      omega
    · have hm := (smallDivisors_spec (D:=89)).mpr ⟨by omega,hp.1,hpd⟩
      rw [witness_small_divisors.2.1] at hm
      have he := List.mem_singleton.mp hm
      omega
    · have hm := (smallDivisors_spec (D:=89)).mpr ⟨by omega,hp.1,hpd⟩
      rw [witness_small_divisors.2.2.1] at hm
      have he := List.mem_singleton.mp hm
      omega
  · omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness_anchor_coprime :
    Nat.Coprime (oldN-65) oldN ∧ Nat.Coprime (oldN-77) oldN ∧
    Nat.Coprime (oldN-89) oldN ∧ Nat.Coprime (newN-65) newN ∧
    Nat.Coprime (newN-77) newN ∧ Nat.Coprime (newN-89) newN := by decide

theorem witness_actual_unique_blocker (a c : Nat) (ha : a∈[65,77,89])
    (hc : c<a) (hs : selected oldN c)
    (hbad : ¬Nat.Coprime (oldN-a) (oldN-c)) : c=31 := by
  have hn : 89<oldN := by decide
  have hcases : a=65 ∨ a=77 ∨ a=89 := by simpa using ha
  rcases hcases with rfl|rfl|rfl
  · apply unique_target_blocker (selected_greedy oldN) (by decide : 2∣oldN)
      (by decide : 0<31) (q:=17) (by decide) (by decide) (by decide)
      witness_anchor_coprime.1 _ hc hs hbad
    intro p hp hpa hpd
    have hmem := (smallDivisors_spec (D:=89)).mpr ⟨by omega,hp.1,hpd⟩
    rw [witness_small_divisors.1] at hmem
    exact List.mem_singleton.mp hmem
  · apply unique_target_blocker (selected_greedy oldN) (by decide : 2∣oldN)
      (by decide : 0<31) (q:=23) (by decide) (by decide) (by decide)
      witness_anchor_coprime.2.1 _ hc hs hbad
    intro p hp hpa hpd
    have hmem := (smallDivisors_spec (D:=89)).mpr ⟨by omega,hp.1,hpd⟩
    rw [witness_small_divisors.2.1] at hmem
    exact List.mem_singleton.mp hmem
  · apply unique_target_blocker (selected_greedy oldN) (by decide : 2∣oldN)
      (by decide : 0<31) (q:=29) (by decide) hn (by decide)
      witness_anchor_coprime.2.2.1 _ hc hs hbad
    intro p hp hpa hpd
    have hmem := smallDivisors_spec.mpr ⟨hpa,hp.1,hpd⟩
    rw [witness_small_divisors.2.2.1] at hmem
    exact List.mem_singleton.mp hmem

#print axioms fanout_certificate
#print axioms prefix_residue_eq
#print axioms forced_owner
#print axioms unique_target_blocker
#print axioms target_rejected
#print axioms target_forced_after_deletion
#print axioms target_quarter_rough
#print axioms scan_correct
#print axioms witness_old
#print axioms witness_new
#print axioms witness_gain
#print axioms witness_small_divisors
#print axioms witness_quarter_rough
#print axioms witness_anchor_coprime
#print axioms witness_actual_unique_blocker

end Erdos460.QuarterFanout
