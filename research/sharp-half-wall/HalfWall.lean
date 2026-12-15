import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Data.Nat.Log
import Mathlib.Tactic
set_option warningAsError true
open scoped BigOperators
open Function
namespace Erdos460.HalfWall

-- Exact anchored predicate from the merged AcquisitionFixedPoint module.
def Greedy (n : Nat) (S : Nat → Prop) : Prop :=
  ∀ d, S d ↔ d < n ∧ ∀ a, a < d → S a → Nat.Coprime (n-d) (n-a)

def selected (n d : Nat) : Prop :=
  d < n ∧ ∀ a, (ha : a < d) → selected n a → Nat.Coprime (n-d) (n-a)
termination_by d

theorem selected_greedy (n : Nat) : Greedy n (selected n) := by
  intro d
  rw [selected]

def band (q : ℕ) : Finset ℕ := (Finset.Ioc q (2*q)).filter Nat.Prime

def residue (q r : ℕ) : ℕ := if q≤r ∧ r≤2*q then 2*q+1 else 2*q+2

private theorem simultaneous (q H : ℕ) (_hq : q.Prime) :
    ∃ n>max H (2*q+1), ∀ r : ℕ, r.Prime → r≤2*q+1 → n ≡ residue q r [MOD r] := by
  classical
  let T := (2*q+1).primesLE
  have hT (r : ℕ) (hr : r∈T) : r≤2*q+1 ∧ r.Prime := Nat.mem_primesLE.mp hr
  have hne : ∀ r∈T, id r ≠ 0 := fun r hr => (hT r hr).2.ne_zero
  have hpair : Set.Pairwise (T:Set ℕ) (Nat.Coprime on id) := by
    intro x hx y hy hxy
    exact (Nat.coprime_primes (hT x hx).2 (hT y hy).2).mpr hxy
  let z := Nat.chineseRemainderOfFinset (residue q) id T hne hpair
  let P := ∏ r∈T, r
  have hP : 0<P := Finset.prod_pos fun r hr => (hT r hr).2.pos
  let n := z.val + (max H (2*q+1)+1)*P
  have hn : max H (2*q+1)<n := by
    dsimp [n]
    have := Nat.mul_le_mul_left (max H (2*q+1)+1) (show 1≤P by omega)
    omega
  refine ⟨n,hn,?_⟩
  intro r hr hrle
  have hrT : r∈T := Nat.mem_primesLE.mpr ⟨hrle,hr⟩
  have hdiv : r∣P := Finset.dvd_prod_of_mem id hrT
  have hz := z.property r hrT
  have hdiv' : r∣(max H (2*q+1)+1)*P := dvd_mul_of_dvd_right hdiv _
  have hadd := Nat.ModEq.add hz hdiv'.modEq_zero_nat
  simpa [n] using hadd

private theorem congr_dvd {n a r : ℕ} (han : a≤n) (h : n ≡ a [MOD r]) : r∣n-a :=
  (Nat.modEq_iff_dvd' han).mp h.symm

private theorem congr_of_dvd {n a r : ℕ} (han : a≤n) (h : r∣n-a) : n ≡ a [MOD r] :=
  ((Nat.modEq_iff_dvd' han).mpr h).symm

private theorem no_dvd_a {q r : ℕ} (_hq : 3≤q) (hr : r.Prime) (hqr : q≤r) (hrq : r≤2*q) : ¬r∣2*q+1 := by
  intro hd
  by_cases he : r=q
  · subst r
    have hh := Nat.dvd_sub hd (show q∣2*q from dvd_mul_left _ _)
    rw [show 2*q+1-2*q=1 by omega] at hh
    exact hr.not_dvd_one hh
  · obtain ⟨k,hk⟩ := hd
    have hk2 : 2≤k := by
      by_contra! h
      have he' : k=0 ∨ k=1 := by omega
      rcases he' with rfl|rfl
      · simp at hk
      · simp at hk; omega
    have hmul := Nat.mul_le_mul_left r hk2
    omega

private theorem no_mod_succ {r a : ℕ} (hr : r.Prime) : ¬ a+1 ≡ a [MOD r] := by
  intro h
  exact hr.not_dvd_one (Nat.add_modEq_left_iff.mp h)

/-- The row is genuinely anchor-eligible, and its least prime factor is
exactly q=(a-1)/2, not a small-prime artefact. -/
theorem exact_row_geometry {q n : ℕ} (hq : q.Prime) (hq3 : 3≤q) (hn : 2*q+1<n)
    (hmod : ∀ r : ℕ, r.Prime → r≤2*q+1 → n ≡ residue q r [MOD r]) :
    2∣n ∧ Nat.Coprime (n-(2*q+1)) n ∧ q∣n-1 ∧
    q∣n-(2*q+1) ∧
    (∀ r : ℕ, r.Prime → r∣n-(2*q+1) → q≤r) ∧
    (∀ p∈band q, p∣n-(2*q+1)) := by
  let a := 2*q+1
  have ha : a<n := hn
  have hqmod : n ≡ a [MOD q] := by
    simpa [residue, a, show q≤2*q by omega] using hmod q hq (by omega)
  have hq1 : q∣n-1 := by
    apply congr_dvd (by omega : 1≤n)
    apply hqmod.trans
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' (by dsimp [a]; omega : 1≤a)).mpr
    change q∣2*q+1-1
    rw [show 2*q+1-1=2*q by omega]
    exact dvd_mul_left _ _
  have hqA : q∣n-a := congr_dvd ha.le hqmod
  have hEven : 2∣n := by
    have he : n ≡ a+1 [MOD 2] := by
      simpa [residue,a,show ¬q≤2 by omega] using hmod 2 Nat.prime_two (by omega)
    have hd : 2∣a+1 := ⟨q+1,by dsimp [a]; omega⟩
    exact Nat.modEq_zero_iff_dvd.mp (he.trans hd.modEq_zero_nat)
  have hlow (r : ℕ) (hr : r.Prime) (hrd : r∣n-a) : q≤r := by
    by_contra! hrq
    have hm : n ≡ a+1 [MOD r] := by
      simpa [residue,a,show ¬q≤r by omega] using hmod r hr (by omega)
    exact no_mod_succ hr (hm.symm.trans (congr_of_dvd ha.le hrd))
  have hcop : Nat.Coprime (n-a) n := by
    by_contra hc
    obtain ⟨r,hr,hrm,hrn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hdiv : r∣a := by
      have hh := Nat.dvd_sub hrn hrm
      rwa [show n-(n-a)=a by omega] at hh
    have hrle := Nat.le_of_dvd (by dsimp [a]; omega : 0<a) hdiv
    have hrq := hlow r hr hrm
    by_cases hru : r≤2*q
    · exact no_dvd_a hq3 hr hrq hru hdiv
    · have hm : n ≡ a+1 [MOD r] := by
        simpa [residue,a,show ¬r≤2*q by omega] using hmod r hr hrle
      exact no_mod_succ hr (hm.symm.trans (congr_of_dvd ha.le hrm))
  refine ⟨hEven,hcop,hq1,hqA,hlow,?_⟩
  intro p hp
  obtain ⟨hpb,hprime⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpl,hpu⟩ := Finset.mem_Ioc.mp hpb
  apply congr_dvd ha.le
  simpa [residue,a,hpl.le,hpu] using hmod p hprime (by omega)

private theorem zero_sel {n : ℕ} {S : ℕ→Prop} (hS : Greedy n S) (hn : 0<n) : S 0 :=
  (hS 0).mpr ⟨hn,fun a ha => by omega⟩

private theorem one_sel {n : ℕ} {S : ℕ→Prop} (hS : Greedy n S) (hn : 1<n) : S 1 := by
  apply (hS 1).mpr
  refine ⟨hn,?_⟩
  intro a ha _
  have he : a=0 := by omega
  subst a
  rw [Nat.sub_zero]
  have hsum : n=n-1+1 := by omega
  nth_rw 2 [hsum]
  simp

private theorem positive_eligible {n d : ℕ} {S : ℕ→Prop} (hS : Greedy n S) (hd : 0<d) (hs : S d) : Nat.Coprime (n-d) n := by
  have hdn := ((hS d).mp hs).1
  have hc := ((hS d).mp hs).2 0 hd (zero_sel hS (by omega))
  simpa using hc

private theorem eligible_odd {n d : ℕ} (hn : 2∣n) (hc : Nat.Coprime (n-d) n) : d%2=1 := by
  by_contra! he
  have h2 : 2∣d := Nat.dvd_of_mod_eq_zero (by omega)
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨2,Nat.prime_two,Nat.dvd_sub hn h2,hn⟩) hc

/-- For every p>q, the row a=2q+1 is its first *eligible* hit.
Earlier p-hits cannot be selected at an even anchor. -/
theorem no_earlier_target {q n p d : ℕ} {S : ℕ→Prop} (hS : Greedy n S)
    (hq3 : 3≤q) (hn : 2*q+1<n) (he : 2∣n) (hp : p.Prime) (hqp : q<p) (hpU : p≤2*q)
    (hpa : p∣n-(2*q+1)) (hd : d<2*q+1) (hs : S d) : ¬p∣n-d := by
  intro hpd
  by_cases hd0 : d=0
  · subst d
    simp only [Nat.sub_zero] at hpd
    have hh := Nat.dvd_sub hpd hpa
    rw [show n-(n-(2*q+1))=2*q+1 by omega] at hh
    exact no_dvd_a hq3 hp hqp.le hpU hh
  · have hc := positive_eligible hS (by omega : 0<d) hs
    have hodd := eligible_odd he hc
    have hgap : p∣2*q+1-d := by
      have hh := Nat.dvd_sub hpd hpa
      rwa [show n-d-(n-(2*q+1))=2*q+1-d by omega] at hh
    have ht : 2∣2*q+1-d := Nat.dvd_of_mod_eq_zero (by omega)
    have hp2 : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
    have hprod := hp2.mul_dvd_of_dvd_of_dvd ht hgap
    have := Nat.le_of_dvd (by omega : 0<2*q+1-d) hprod
    omega

/-- Actual rejection and owner-free future targets for any true greedy scan. -/
theorem actual_row {q n : ℕ} {S : ℕ→Prop} (hS : Greedy n S)
    (hq : q.Prime) (hq3 : 3≤q) (hn : 2*q+1<n)
    (hmod : ∀ r : ℕ, r.Prime → r≤2*q+1 → n ≡ residue q r [MOD r]) :
    S 1 ∧ ¬S (2*q+1) ∧ Nat.Coprime (n-(2*q+1)) n ∧
    (∀ r : ℕ, r.Prime → r∣n-(2*q+1) → q≤r) ∧
    (∀ p∈band q, p∣n-(2*q+1) ∧ ∀ d≤2*q+1, S d → ¬p∣n-d) := by
  obtain ⟨he,hcop,hq1,hqa,hlow,hband⟩ := exact_row_geometry hq hq3 hn hmod
  have hs1 := one_sel hS (by omega)
  have hrej : ¬ S (2*q+1) := by
    intro hs
    have hc := ((hS _).mp hs).2 1 (by omega) hs1
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,hqa,hq1⟩) hc
  refine ⟨hs1,hrej,hcop,hlow,?_⟩
  intro p hp
  obtain ⟨hpb,hprime⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpl,hpu⟩ := Finset.mem_Ioc.mp hpb
  refine ⟨hband p hp,?_⟩
  intro d hd hs
  have hlt : d<2*q+1 := by
    by_contra! h
    have hh : d=2*q+1 := by omega
    exact hrej (hh ▸ hs)
  exact no_earlier_target hS hq3 hn he hprime hpl hpu (hband p hp) hlt hs

/-- The sharp row has exactly one previously acquired prime blocker. -/
theorem unique_blocker {q n r d : ℕ} {S : ℕ→Prop} (hS : Greedy n S)
    (hq : q.Prime) (hq3 : 3≤q) (hn : 2*q+1<n)
    (hmod : ∀ p : ℕ, p.Prime → p≤2*q+1 → n ≡ residue q p [MOD p])
    (hr : r.Prime) (hra : r∣n-(2*q+1)) (hd : d<2*q+1)
    (hs : S d) (hrd : r∣n-d) : r=q := by
  obtain ⟨he,_,_,_,hlow,_⟩ := exact_row_geometry hq hq3 hn hmod
  have hqr := hlow r hr hra
  have hgap : r∣2*q+1-d := by
    have hh := Nat.dvd_sub hrd hra
    rwa [show n-d-(n-(2*q+1))=2*q+1-d by omega] at hh
  have hrl := Nat.le_of_dvd (by omega : 0<2*q+1-d) hgap
  have hru : r≤2*q := by
    by_contra! h
    have hm : n ≡ 2*q+2 [MOD r] := by
      simpa [residue, show ¬r≤2*q by omega] using hmod r hr (by omega)
    exact no_mod_succ (a := 2*q+1) hr
      (hm.symm.trans (congr_of_dvd (by omega : 2*q+1≤n) hra))
  by_contra! hh
  exact no_earlier_target hS hq3 hn he hr (by omega) hru hra hd hs hrd

/-- Every delayed prime has a genuine future acquisition by its prime-mark deadline. -/
theorem future_target {n a p : ℕ} {S : ℕ → Prop} (hS : Greedy n S)
    (hp : p.Prime) (hpn : p<n)
    (hno : ∀ d≤a, S d → ¬p∣n-d) :
    ∃ t, a<t ∧ t≤n-p ∧ S t ∧ p∣n-t := by
  by_contra! hex
  have ht : S (n-p) := by
    apply (hS _).mpr
    refine ⟨by have := hp.two_le; omega, ?_⟩
    intro d hd hs
    rw [show n-(n-p)=p by omega]
    apply hp.coprime_iff_not_dvd.mpr
    intro hpd
    by_cases hda : d≤a
    · exact hno d hda hs hpd
    · exact hex d (by omega) hd.le hs hpd
  have hpdiv : p∣n-(n-p) := by rw [show n-(n-p)=p by omega]
  by_cases hta : n-p≤a
  · exact hno _ hta ht hpdiv
  · exact hex _ (by omega) le_rfl ht hpdiv

/-- Arbitrarily high genuine greedy counterexamples to a uniform per-row label cap. -/
theorem arbitrarily_high_sharp_row (q H : ℕ) (hq : q.Prime) (hq3 : 3≤q) :
    ∃ n>max H (2*q+1), 2∣n ∧
      (n-(2*q+1)).Coprime n ∧ q∣n-1 ∧ q∣n-(2*q+1) ∧
      (∀ r : ℕ, r.Prime → r∣n-(2*q+1) → q≤r) ∧
      ∀ S : ℕ→Prop, Greedy n S →
        S 1 ∧ ¬S (2*q+1) ∧
        (∀ r d, r.Prime → r∣n-(2*q+1) → d<2*q+1 → S d → r∣n-d → r=q) ∧
        ∀ p∈band q, p∣n-(2*q+1) ∧
          ∃ t, 2*q+1<t ∧ t≤n-p ∧ S t ∧ p∣n-t := by
  obtain ⟨n,hn,hm⟩ := simultaneous q H hq
  have hn' : 2*q+1<n := lt_of_le_of_lt (le_max_right _ _) hn
  obtain ⟨he,hcop,hq1,hqa,hlow,_⟩ := exact_row_geometry hq hq3 hn' hm
  refine ⟨n,hn,he,hcop,hq1,hqa,hlow,?_⟩
  intro S hS
  obtain ⟨hs1,hr,_,_,hb⟩ := actual_row hS hq hq3 hn' hm
  refine ⟨hs1,hr,?_,?_⟩
  · intro r d hr hra hd hs hrd
    exact unique_blocker hS hq hq3 hn' hm hr hra hd hs hrd
  intro p hp
  have hpp := (Finset.mem_filter.mp hp).2
  have hpU := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
  exact ⟨(hb p hp).1,future_target hS hpp (by omega) (hb p hp).2⟩

def dyadic (j : ℕ) : Finset ℕ :=
  (Finset.Ico (2^j) (2^(j+1))).filter Nat.Prime

/-- The dyadic prime bands cannot have bounded cardinality. -/
theorem band_unbounded (K : ℕ) :
    ∃ q : ℕ, q.Prime ∧ 3≤q ∧ K≤(band q).card := by
  classical
  by_contra! h
  have hd (j : ℕ) : (dyadic j).card ≤ K+2 := by
    by_cases hj : j≤1
    · have hc := Finset.card_le_card (Finset.filter_subset Nat.Prime (Finset.Ico (2^j) (2^(j+1))))
      change (dyadic j).card ≤ _ at hc
      rw [Nat.card_Ico] at hc
      interval_cases j <;> norm_num at hc <;> omega
    · by_cases hn : (dyadic j).Nonempty
      · let q := (dyadic j).min' hn
        have hq : q ∈ dyadic j := Finset.min'_mem _ _
        obtain ⟨hqi,hqp⟩ := Finset.mem_filter.mp hq
        obtain ⟨hql,hqu⟩ := Finset.mem_Ico.mp hqi
        have hq3 : 3≤q := by
          have ht : 2^2 ≤ 2^j := Nat.pow_le_pow_right (by decide : 0<2) (by omega)
          norm_num at ht
          omega
        have hsub : (dyadic j).erase q ⊆ band q := by
          intro p hp
          obtain ⟨hpne,hpm⟩ := Finset.mem_erase.mp hp
          obtain ⟨hpi,hpp⟩ := Finset.mem_filter.mp hpm
          obtain ⟨_,hpu⟩ := Finset.mem_Ico.mp hpi
          have hmin : q≤p := Finset.min'_le _ _ hpm
          rw [pow_succ] at hpu
          exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega,by omega⟩,hpp⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hq] at hc
        have := h q hqp hq3
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.card_empty]
        omega
  let f : ℕ→ℝ := Set.indicator {p | p.Prime} (fun p => 1/(p:ℝ))
  have hf (p : ℕ) : 0≤f p := by
    unfold f Set.indicator
    split <;> positivity
  have hb (j : ℕ) :
      (∑ p ∈ Finset.Ico (2^j) (2^(j+1)), f p) ≤ (K+2:ℝ)*(1/2)^j := by
    have he : (∑ p ∈ Finset.Ico (2^j) (2^(j+1)), f p) =
        ∑ p ∈ dyadic j, 1/(p:ℝ) := by
      unfold dyadic
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p _
      simp [f, Set.indicator]
    rw [he]
    calc
      _ ≤ ∑ _p ∈ dyadic j, (1/2:ℝ)^j := by
        apply Finset.sum_le_sum
        intro p hp
        have hpL := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
        rw [div_pow,one_pow]
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hpL)
      _ = ((dyadic j).card:ℝ)*(1/2)^j := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hd j) (by positivity)
  have hc (J : ℕ) : (∑ p ∈ Finset.range (2^J), f p) ≤
      ∑ j ∈ Finset.range J, (K+2:ℝ)*(1/2)^j := by
    induction J with
    | zero => simp [f,Set.indicator]
    | succ J ih =>
        rw [← Finset.sum_range_add_sum_Ico _ (Nat.pow_le_pow_right (by decide : 0<2) (by omega : J≤J+1))]
        rw [Finset.sum_range_succ]
        exact add_le_add ih (hb J)
  apply not_summable_one_div_on_primes
  apply summable_of_sum_range_le (c := 2*(K+2:ℝ)) hf
  intro N
  calc
    _ ≤ ∑ p ∈ Finset.range (2^N), f p :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.lt_two_pow_self (n := N)).le) (fun p _ _ => hf p)
    _ ≤ ∑ j ∈ Finset.range N, (K+2:ℝ)*(1/2)^j := hc N
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      calc
        _ ≤ (K+2:ℝ)*2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le N) (by positivity)
        _ = _ := mul_comm _ _

/-- For every K and height threshold H, a rejected, anchor-eligible
row with least prime factor (a-1)/2 has at least K distinct prime
labels that are acquired strictly later. No uniform label cap survives. -/
theorem unbounded_sharp_half_wall (K H : ℕ) :
    ∃ q n : ℕ, q.Prime ∧ 3≤q ∧ K≤(band q).card ∧
      n>max H (2*q+1) ∧ 2∣n ∧
      (n-(2*q+1)).Coprime n ∧ q∣n-1 ∧ q∣n-(2*q+1) ∧
      (∀ r : ℕ, r.Prime → r∣n-(2*q+1) → q≤r) ∧
      selected n 1 ∧ ¬ selected n (2*q+1) ∧
      (∀ r d, r.Prime → r∣n-(2*q+1) → d<2*q+1 → selected n d → r∣n-d → r=q) ∧
      ∀ p∈band q, p∣n-(2*q+1) ∧
        ∃ t, 2*q+1<t ∧ t≤n-p ∧ selected n t ∧ p∣n-t := by
  obtain ⟨q,hqp,hq3,hK⟩ := band_unbounded K
  obtain ⟨n,hn,he,hcop,hq1,hqa,hlow,hS⟩ :=
    arbitrarily_high_sharp_row q H hqp hq3
  exact ⟨q,n,hqp,hq3,hK,hn,he,hcop,hq1,hqa,hlow,hS _ (selected_greedy n)⟩

#print axioms unique_blocker
#print axioms band_unbounded
#print axioms unbounded_sharp_half_wall
#print axioms arbitrarily_high_sharp_row
end Erdos460.HalfWall
