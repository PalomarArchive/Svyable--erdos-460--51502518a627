import AcquisitionFixedPoint
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Data.Nat.Factors
import Mathlib.Tactic

set_option warningAsError true
open scoped BigOperators
namespace Erdos460.Acquisition.QuarterWeightWall

def OddWheel (n D : ℕ) : Prop :=
  D < n ∧ 2 ∣ n ∧ ∀ p, Nat.Prime p → p ≠ 2 → p ≤ D → p ∣ n-1

theorem selected_one {n : ℕ} {S : ℕ → Prop} (h : Greedy n S) (hn : 1<n) :
    S 1 := by
  apply (h 1).mpr
  refine ⟨hn,?_⟩
  intro a ha _
  have : a=0 := by omega
  subst a
  by_contra hc
  obtain ⟨p,hp,h1,h2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have hd := Nat.dvd_sub h2 h1
  simp only [Nat.sub_zero] at hd
  have he : n-(n-1)=1 := by omega
  rw [he] at hd
  exact hp.not_dvd_one hd

theorem odd_wheel_dvd_iff {n D d p : ℕ} (h : OddWheel n D)
    (hd : 1≤d ∧ d≤D) (hp : Nat.Prime p) (hp2 : p≠2) (hpD : p≤D) :
    p ∣ n-d ↔ p ∣ d-1 := by
  have hn := h.2.2 p hp hp2 hpD
  have hnD := h.1
  constructor
  · intro hv
    have hh := Nat.dvd_sub hn hv
    rwa [show n-1-(n-d)=d-1 by omega] at hh
  · intro hv
    have hh := Nat.dvd_sub hn hv
    rwa [show n-1-(d-1)=n-d by omega] at hh

/-- All positive selected offsets through D are 1 and shifted powers of 2.
The shift wheel is on n-1, and the seed is even. -/
theorem selected_iff {n D d : ℕ} {S : ℕ → Prop} (h : OddWheel n D)
    (g : Greedy n S) (hd : 1≤d ∧ d≤D) :
    S d ↔ d=1 ∨ ∃ k : ℕ, 1≤k ∧ d=1+2^k := by
  have hdn : d<n := by have := h.1; omega
  have h1 := selected_one g (by omega : 1<n)
  constructor
  · intro hs
    by_cases he : d=1
    · exact Or.inl he
    · right
      have htwo : ¬2 ∣ d := by
        intro hv
        have hp := Nat.dvd_sub h.2.1 hv
        have hc := greedy_pairwise g hs (greedy_zero g (by omega)) (by omega : d≠0)
        exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) hp (by simpa using h.2.1) hc
      have hfac : ∀ {p : ℕ}, Nat.Prime p → p ∣ d-1 → p=2 := by
        intro p hp hpdiv
        by_contra hp2
        have hpD : p≤D := (Nat.le_of_dvd (by omega : 0<d-1) hpdiv).trans (by omega)
        have hpd := (odd_wheel_dvd_iff h hd hp hp2 hpD).mpr hpdiv
        have hc := greedy_pairwise g hs h1 he
        exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpd (h.2.2 p hp hp2 hpD) hc
      let k := (d-1).primeFactorsList.length
      have hk : d-1=2^k := Nat.eq_prime_pow_of_unique_prime_dvd (by omega) hfac
      refine ⟨k,?_,by omega⟩
      by_contra! h0
      have hk0 : k=0 := by omega
      rw [hk0,pow_zero] at hk
      exact htwo (by omega)
  · rintro (rfl | ⟨k,hk,rfl⟩)
    · exact h1
    · apply (g _).mpr
      refine ⟨hdn,?_⟩
      intro a ha _
      by_contra hc
      obtain ⟨p,hp,hpd,hpa⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
      have hgap := Nat.dvd_sub hpa hpd
      rw [show n-a-(n-(1+2^k))=1+2^k-a by omega] at hgap
      have hpD : p≤D := (Nat.le_of_dvd (by omega : 0<1+2^k-a) hgap).trans (by omega)
      by_cases hp2 : p=2
      · subst p
        have he : 2 ∣ 2^k := dvd_pow_self 2 (by omega)
        have hn := h.2.1
        omega
      · have hd1 := (odd_wheel_dvd_iff h hd hp hp2 hpD).mp hpd
        have hpow : p ∣ 2^k := by simpa using hd1
        exact hp2 (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two |>.mp (hp.dvd_of_dvd_pow hpow))

def rejectedQuarter (n d : ℕ) : Prop :=
  0<d ∧ d<n ∧ Nat.Coprime (n-d) n ∧
    (∀ p, Nat.Prime p → p ∣ n-d → d < 4*p)

theorem rejected_prime_row {n D p : ℕ} {S : ℕ → Prop}
    (h : OddWheel n D) (g : Greedy n S)
    (hp : Nat.Prime p) (hp3 : 3≤p) (hd : 1+2*p≤D) :
    rejectedQuarter n (1+2*p) ∧ ¬S (1+2*p) := by
  let d := 1+2*p
  have hdn : d<n := by have := h.1; omega
  have hpd : p ∣ n-d := (odd_wheel_dvd_iff h ⟨by omega,hd⟩ hp (by omega) (by omega)).mpr
    (by simp)
  have hno2 : ¬2 ∣ n-d := by
    have hn := h.2.1
    omega
  have unique_small : ∀ q, Nat.Prime q → q≤D → q ∣ n-d → q=p := by
    intro q hq hqD hqd
    have hq2 : q≠2 := by intro he; subst q; exact hno2 hqd
    have hdiv := (odd_wheel_dvd_iff h ⟨by omega,hd⟩ hq hq2 hqD).mp hqd
    have hmul : q ∣ 2*p := by simp at hdiv; exact hdiv
    rcases hq.dvd_mul.mp hmul with h2 | hp'
    · exact False.elim (hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2))
    · exact (Nat.prime_dvd_prime_iff_eq hq hp).mp hp'
  refine ⟨⟨by omega,hdn,?_,?_⟩,?_⟩
  · by_contra hc
    obtain ⟨q,hq,hqd,hqn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hqD : q≤D := (Nat.le_of_dvd (by omega : 0<d) (by
      have hv := Nat.dvd_sub hqn hqd
      rwa [show n-(n-d)=d by omega] at hv)).trans hd
    have he := unique_small q hq hqD hqd
    subst q
    have h1 := h.2.2 p hp (by omega) (by omega)
    have hv := Nat.dvd_sub hqn h1
    rw [show n-(n-1)=1 by omega] at hv
    exact hp.not_dvd_one hv
  · intro q hq hqd
    by_cases hqD : q≤D
    · have he := unique_small q hq hqD hqd
      subst q
      omega
    · omega
  · intro hs
    have h1 := selected_one g (by omega : 1<n)
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpd (h.2.2 p hp (by omega) (by omega))
      (greedy_pairwise g hs h1 (by omega))

noncomputable def prefixWeight (S : ℕ → Prop) (D : ℕ) : ℝ := by
  classical
  exact ∑ d ∈ (Finset.Icc 1 D).filter S, 1/(d:ℝ)

theorem geometric_bound (D : ℕ) :
    (∑ k ∈ Finset.range D, (1:ℝ)/2^(k+1)) ≤ 1 - 1/(2:ℝ)^D := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Finset.sum_range_succ]
    calc
      _ ≤ (1-1/(2:ℝ)^D) + 1/2^(D+1) := add_le_add_left ih _
      _ = _ := by rw [pow_succ]; field_simp; ring

theorem exponent_le_two_pow (k : ℕ) : k≤2^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have hp : 0 < (2:ℕ)^k := by positivity
    omega

/-- The whole selected prefix is bounded independently of the wheel size. -/
theorem shifted_wheel_prefix_bound {n D : ℕ} {S : ℕ → Prop}
    (h : OddWheel n D) (g : Greedy n S) :
    prefixWeight S D ≤ 2 := by
  classical
  let T := (Finset.range D).image (fun k => 1+2^(k+1))
  have hsub : (Finset.Icc 1 D).filter S ⊆ insert 1 T := by
    intro d hd
    have hd' := Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
    rcases (selected_iff h g hd').mp (Finset.mem_filter.mp hd).2 with he | ⟨k,hk,he⟩
    · simp [he]
    · apply Finset.mem_insert_of_mem
      have hkD : k ≤ D := by
        have hpow := exponent_le_two_pow k
        omega
      apply Finset.mem_image.mpr
      refine ⟨k-1,Finset.mem_range.mpr (by omega),?_⟩
      rw [show k-1+1=k by omega]
      omega
  have hnot : 1 ∉ T := by
    intro hm
    obtain ⟨k,_,he⟩ := Finset.mem_image.mp hm
    have hp : 0 < (2:ℕ)^(k+1) := by positivity
    omega
  have hinj : Function.Injective (fun k : ℕ => 1+2^(k+1)) := by
    intro a b he
    dsimp at he
    have hh : (2:ℕ)^(a+1)=2^(b+1) := by omega
    have he' := (Nat.pow_right_injective (by decide : 1<2)) hh
    omega
  unfold prefixWeight
  calc
    _ ≤ ∑ d ∈ insert 1 T, 1/(d:ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _ = 1 + ∑ k ∈ Finset.range D, 1/((1+2^(k+1):ℕ):ℝ) := by
      rw [Finset.sum_insert hnot]
      unfold T
      rw [Finset.sum_image (fun a _ b _ he => hinj he)]
      norm_num
    _ ≤ 1 + ∑ k ∈ Finset.range D, (1:ℝ)/2^(k+1) := by
      apply add_le_add_right
      apply Finset.sum_le_sum
      intro k _
      apply one_div_le_one_div_of_le (by positivity)
      push_cast
      linarith
    _ ≤ 2 := by
      have hh := geometric_bound D
      have hp : 0 ≤ (1:ℝ)/2^D := by positivity
      linarith

def oddProduct : ℕ → ℕ
  | 0 => 1
  | k+1 => oddProduct k * (2*k+1)

theorem oddProduct_odd (D : ℕ) : Odd (oddProduct D) := by
  induction D with
  | zero => exact ⟨0,rfl⟩
  | succ D ih =>
    rw [oddProduct]
    exact ih.mul ⟨D,by omega⟩

theorem oddProduct_factor (D k : ℕ) (hk : k<D) :
    2*k+1 ∣ oddProduct D := by
  induction D with
  | zero => omega
  | succ D ih =>
    rw [oddProduct]
    by_cases h : k<D
    · exact dvd_mul_of_dvd_left (ih h) _
    · have he : k=D := by omega
      subst k
      exact dvd_mul_left _ _

theorem oddProduct_dvd (D q : ℕ) (hq : Odd q) (hD : q≤D) :
    q ∣ oddProduct D := by
  obtain ⟨k,hk⟩ := hq
  rw [hk]
  exact oddProduct_factor D k (by omega)

/-- Construct arbitrary large even endpoints satisfying an odd wheel. -/
theorem oddWheel_exists (D N : ℕ) : ∃ n, N≤n ∧ D^2<n ∧ OddWheel n D := by
  let Q := oddProduct D
  let n := 1+Q*(2*(D^2+D+N)+1)
  have hQo : Odd Q := oddProduct_odd D
  have hQpos : 0<Q := by obtain ⟨k,hk⟩ := hQo; omega
  have hmul : 2*(D^2+D+N)+1 ≤ Q*(2*(D^2+D+N)+1) := by
    calc
      _ = 1*(2*(D^2+D+N)+1) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (show 1≤Q by omega)
  have hnD : D<n := by dsimp [n]; omega
  refine ⟨n,by dsimp [n]; omega,by dsimp [n]; omega,hnD,?_,?_⟩
  · have hodd : Odd (Q*(2*(D^2+D+N)+1)) := hQo.mul ⟨D^2+D+N,by omega⟩
    obtain ⟨k,hk⟩ := hodd
    dsimp [n]
    omega
  · intro p hp hp2 hpD
    have hpd := oddProduct_dvd D p (hp.odd_of_ne_two hp2) hpD
    have he : n-1=Q*(2*(D^2+D+N)+1) := by dsimp [n]; omega
    rw [he]
    exact dvd_mul_of_dvd_left hpd _

/-- The displayed rows are all blocked by the same actual positive
owner, independently of any witness assignment convention. -/
theorem row_blocked_by_one {n D p : ℕ} (h : OddWheel n D)
    (hp : Nat.Prime p) (hp3 : 3≤p) (hd : 1+2*p≤D) :
    ¬Nat.Coprime (n-(1+2*p)) (n-1) := by
  have hpd : p ∣ n-(1+2*p) :=
    (odd_wheel_dvd_iff h ⟨by omega,hd⟩ hp (by omega) (by omega)).mpr (by simp)
  exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpd (h.2.2 p hp (by omega) (by omega))

noncomputable def quarterRejectedWeight (n D : ℕ) (S : ℕ → Prop) : ℝ := by
  classical
  exact ∑ d ∈ (Finset.Icc 1 D).filter (fun d => rejectedQuarter n d ∧ ¬S d ∧ ¬Nat.Coprime (n-d) (n-1)), 1/(d:ℝ)

noncomputable def oddPrimeTail (K : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 3 K).filter Nat.Prime, 1/(p:ℝ)

/-- Standard reciprocal-prime divergence, with the finite endpoint
convention adapted from ShiftTailWeight in PR #123. -/
theorem oddPrimeTail_unbounded (C : ℝ) : ∃ K, C < oddPrimeTail K := by
  classical
  by_contra! h
  apply not_summable_one_div_on_primes
  let H := (Finset.range 3).filter Nat.Prime
  apply summable_of_sum_range_le (c := (∑ p ∈ H, 1/(p:ℝ)) + C)
  · intro i
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    split <;> positivity
  · intro m
    let P := (Finset.range m).filter Nat.Prime
    let T := (Finset.Icc 3 m).filter Nat.Prime
    have hsub : P ⊆ H ∪ T := by
      intro p hp
      obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hp
      have hpm := Finset.mem_range.mp hi
      by_cases hh : p<3
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hh,hp⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hp⟩)
    have hdis : Disjoint H T := by
      apply Finset.disjoint_left.mpr
      intro p hp ht
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
      have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).1
      omega
    have hs := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun p : ℕ => (1:ℝ)/p) hsub (by intros; positivity)
    rw [Finset.sum_union hdis] at hs
    have ht := h m
    change (∑ p ∈ T, (1:ℝ)/p) ≤ C at ht
    calc
      _ = ∑ p ∈ P, (1:ℝ)/p := by simp [P,Finset.sum_filter,Set.indicator_apply]
      _ ≤ _ := by linarith

theorem quarter_rejected_lower {n D K : ℕ} {S : ℕ → Prop}
    (h : OddWheel n D) (g : Greedy n S) (hK : 1+2*K≤D) :
    oddPrimeTail K / 3 ≤ quarterRejectedWeight n D S := by
  classical
  let P := (Finset.Icc 3 K).filter Nat.Prime
  let R := P.image (fun p => 1+2*p)
  have hsub : R ⊆ (Finset.Icc 1 D).filter (fun d => rejectedQuarter n d ∧ ¬S d ∧ ¬Nat.Coprime (n-d) (n-1)) := by
    intro d hd
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hd
    have hp' := Finset.mem_filter.mp hp
    have hpK := Finset.mem_Icc.mp hp'.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,
      ⟨(rejected_prime_row h g hp'.2 hpK.1 (by omega)).1,
        (rejected_prime_row h g hp'.2 hpK.1 (by omega)).2,
        row_blocked_by_one h hp'.2 hpK.1 (by omega)⟩⟩
  unfold oddPrimeTail quarterRejectedWeight
  calc
    _ = ∑ p ∈ P, (1/(p:ℝ))/3 := by rw [Finset.sum_div]
    _ ≤ ∑ p ∈ P, 1/((1+2*p:ℕ):ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      have hp3 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
      have hpR : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
      push_cast
      have he : 1/(p:ℝ)/3 = 1/(3*p) := by ring
      rw [he]
      apply one_div_le_one_div_of_le (by positivity)
      have hp1 : (1:ℝ)≤p := by exact_mod_cast (show 1≤p by omega)
      linarith
    _ = ∑ d ∈ R, 1/(d:ℝ) := by
      unfold R
      rw [Finset.sum_image]
      intro a _ b _ he
      dsimp at he
      omega
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)

/-- Actual greedy falsifier: no absolute multiplier can charge all
quarter-rough rejected mass, even mass blocked by owner 1 alone,
to selected mass in a common prefix.
The cutoff D is below sqrt(n); this does not assert bounded full weight. -/
theorem unbounded_quarter_rejected_bounded_prefix (C : ℝ) (N : ℕ) :
    ∃ n D : ℕ, N≤n ∧ D^2<n ∧
      ∀ S : ℕ → Prop, Greedy n S →
        prefixWeight S D ≤ 2 ∧ C < quarterRejectedWeight n D S := by
  obtain ⟨K,hK⟩ := oddPrimeTail_unbounded (3*C)
  let D := 1+2*K
  obtain ⟨n,hn,hD,hw⟩ := oddWheel_exists D N
  refine ⟨n,D,hn,hD,fun S g => ⟨shifted_wheel_prefix_bound hw g,?_⟩⟩
  have h := quarter_rejected_lower hw g (le_refl (1+2*K))
  linarith

#print axioms row_blocked_by_one
#print axioms oddPrimeTail_unbounded
#print axioms quarter_rejected_lower
#print axioms unbounded_quarter_rejected_bounded_prefix
#print axioms geometric_bound
#print axioms shifted_wheel_prefix_bound
#print axioms oddProduct_odd
#print axioms oddProduct_dvd
#print axioms oddWheel_exists
#print axioms selected_one
#print axioms odd_wheel_dvd_iff
#print axioms selected_iff
#print axioms rejected_prime_row
end Erdos460.Acquisition.QuarterWeightWall
