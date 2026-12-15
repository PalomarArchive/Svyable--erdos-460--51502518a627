module
public import Finite
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Data.Nat.Factorization.PrimePow

@[expose] public section

open scoped BigOperators
open Filter
namespace Erdos460.DeadlineWall

noncomputable def powersLE (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 N).filter IsPrimePow

noncomputable def envelope (n : ℕ) : ℝ := by
  classical
  exact weight n ((Finset.Ico 1 n).filter IsPrimePow)

theorem envelope_nonneg (n : ℕ) : 0 ≤ envelope n := by
  unfold envelope weight
  exact Finset.sum_nonneg (fun _ _ => by positivity)

/-- No choice of a subset of distinct pure-power deadlines can exceed the
    entire prime-power envelope, regardless of how owners are separated. -/
theorem deadline_sum_le_envelope {n : ℕ} (Q : Finset ℕ) (t : ℕ → ℕ)
    (hi : Set.InjOn t (Q : Set ℕ))
    (ht : ∀ p ∈ Q, 1 ≤ t p ∧ t p < n ∧ IsPrimePow (t p)) :
    (∑ p ∈ Q, 1/((n-t p : ℕ) : ℝ)) ≤ envelope n := by
  classical
  have hsub : Q.image t ⊆ (Finset.Ico 1 n).filter IsPrimePow := by
    intro m hm
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨h1,h2,h3⟩ := ht p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h1,h2⟩,h3⟩
  unfold envelope weight
  have himage : (∑ m ∈ Q.image t, 1 / ((n-m : ℕ) : ℝ)) =
      ∑ p ∈ Q, 1 / ((n-t p : ℕ) : ℝ) := by
    rw [Finset.sum_image hi]
  rw [← himage]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)

theorem prefix_envelope_le (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, envelope n) ≤
      ((powersLE N).card : ℝ) * (harmonic N : ℝ) := by
  classical
  have hform (n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
      envelope n = ∑ m ∈ powersLE N,
        if m<n then 1/((n-m : ℕ) : ℝ) else 0 := by
    unfold envelope weight
    rw [← Finset.sum_filter]
    congr 1
    ext m
    simp only [powersLE,Finset.mem_filter,Finset.mem_Ico,Finset.mem_Icc]
    have hn' := (Finset.mem_Icc.mp hn).2
    constructor
    · rintro ⟨⟨hm1,hm2⟩,hp⟩
      exact ⟨⟨⟨hm1,by omega⟩,hp⟩,hm2⟩
    · rintro ⟨⟨⟨hm1,_⟩,hp⟩,hm2⟩
      exact ⟨⟨hm1,hm2⟩,hp⟩
  have hinner (m : ℕ) :
      (∑ n ∈ Finset.Icc 1 N,
        if m<n then 1/((n-m : ℕ) : ℝ) else 0) ≤ (harmonic N : ℝ) := by
    rw [← Finset.sum_filter]
    let D := (Finset.Icc 1 N).filter (fun n => m<n)
    have hi : Set.InjOn (fun n : ℕ => n-m) (D : Set ℕ) := by
      intro a ha b hb he
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      change a - m = b - m at he
      omega
    have hs : D.image (fun n => n-m) ⊆ Finset.Icc 1 N := by
      intro d hd
      obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hd
      have h := Finset.mem_filter.mp hn
      have hn' := (Finset.mem_Icc.mp h.1).2
      exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    change (∑ n ∈ D, 1/((n-m : ℕ) : ℝ)) ≤ _
    have himage : (∑ d ∈ D.image (fun n => n-m), 1 / (d : ℝ)) =
        ∑ n ∈ D, 1 / ((n-m : ℕ) : ℝ) := by
      rw [Finset.sum_image hi]
    rw [← himage]
    rw [harmonic_eq_sum_Icc]
    push_cast
    simp only [one_div]
    exact Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
  calc
    _ = ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ powersLE N,
        if m<n then 1/((n-m : ℕ) : ℝ) else 0 :=
      Finset.sum_congr rfl hform
    _ = ∑ m ∈ powersLE N, ∑ n ∈ Finset.Icc 1 N,
        if m<n then 1/((n-m : ℕ) : ℝ) else 0 := Finset.sum_comm
    _ ≤ ∑ _m ∈ powersLE N, (harmonic N : ℝ) :=
      Finset.sum_le_sum (fun m _ => hinner m)
    _ = _ := by simp [nsmul_eq_mul]

noncomputable def compositePowers (N : ℕ) : Finset ℕ := by
  classical
  exact (powersLE N).filter (fun m => ¬ m.Prime)

theorem powers_card_le (N : ℕ) :
    (powersLE N).card ≤ Nat.primeCounting N + (compositePowers N).card := by
  classical
  have hs : powersLE N ⊆ N.primesLE ∪ compositePowers N := by
    intro m hm
    have hh := Finset.mem_filter.mp hm
    by_cases hp : m.Prime
    · exact Finset.mem_union.mpr (Or.inl
        (Nat.mem_primesLE.mpr ⟨(Finset.mem_Icc.mp hh.1).2,hp⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hm,hp⟩))
  exact (Finset.card_le_card hs).trans
    (by simpa only [Nat.primesLE_card_eq_primeCounting] using
      Finset.card_union_le N.primesLE (compositePowers N))

theorem composite_power_budget (N : ℕ) :
    ((compositePowers N).card : ℝ) * Real.log 2 ≤
      Chebyshev.psi N - Chebyshev.theta N := by
  classical
  have hs : compositePowers N ⊆ (Finset.Ioc 0 N).filter (fun m => ¬ m.Prime) := by
    intro m hm
    have hh := Finset.mem_filter.mp hm
    have h := Finset.mem_filter.mp hh.1
    have hI := Finset.mem_Icc.mp h.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega,hI.2⟩,hh.2⟩
  have hlow (m : ℕ) (hm : m ∈ compositePowers N) :
      Real.log 2 ≤ ArithmeticFunction.vonMangoldt m := by
    have hp : IsPrimePow m := (Finset.mem_filter.mp
      (Finset.mem_filter.mp hm).1).2
    have hmin := (Nat.minFac_prime hp.ne_one).two_le
    rw [ArithmeticFunction.vonMangoldt_apply,ite_eq_left hp]
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hmin)
  calc
    _ = ∑ _m ∈ compositePowers N, Real.log 2 := by simp [nsmul_eq_mul]
    _ ≤ ∑ m ∈ compositePowers N, ArithmeticFunction.vonMangoldt m :=
      Finset.sum_le_sum hlow
    _ ≤ ∑ m ∈ (Finset.Ioc 0 N).filter (fun m => ¬ m.Prime),
        ArithmeticFunction.vonMangoldt m :=
      Finset.sum_le_sum_of_subset_of_nonneg hs
        (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = _ := by rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]; simp

/-- Elementary Chebyshev upper bounds suffice: the *entire* power envelope
has bounded prefix mean. No pointwise bound on the greedy sum is claimed. -/
theorem envelope_mean :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (∑ n ∈ Finset.Icc 1 N, envelope n) ≤ C * N := by
  obtain ⟨B,hB⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let D := max B 0 / Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  obtain ⟨T,hT⟩ := eventually_atTop.1
    (Chebyshev.eventually_primeCounting_le (ε := 1) (by norm_num))
  obtain ⟨K,hK⟩ := exists_nat_gt T
  let N₀ := max K 4
  let C := (Real.log 4 + 1)*(1+1/Real.log 2) + 2*D
  have hC : 0 ≤ C := by
    dsimp [C]
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    positivity
  refine ⟨C,hC,N₀,?_⟩
  intro N hN
  have hn4 : 4 ≤ N := (le_max_right _ _).trans hN
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn0 : (0 : ℝ) ≤ N := by positivity
  have hT' : T ≤ (N : ℝ) := by
    have hh : K ≤ N := (le_max_left _ _).trans hN
    exact hK.le.trans (by exact_mod_cast hh)
  have hpi : (Nat.primeCounting N : ℝ) ≤
      (Real.log 4+1)*(N : ℝ)/Real.log N := by
    simpa using hT (N : ℝ) hT'
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have hlogle : Real.log 2 ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast (show 2≤N by omega))
  have hp : (Nat.primeCounting N : ℝ) * Real.log N ≤ (Real.log 4+1)*N :=
    (le_div_iff₀ hlog).mp hpi
  have hp' : (Nat.primeCounting N : ℝ) * Real.log 2 ≤ (Real.log 4+1)*N :=
    (mul_le_mul_of_nonneg_left hlogle (by positivity)).trans hp
  have hp'' : (Nat.primeCounting N : ℝ) ≤ ((Real.log 4+1)*N)/Real.log 2 :=
    (le_div_iff₀ hlog2).mpr hp'
  have hprime : (Nat.primeCounting N : ℝ)*(1+Real.log N) ≤
      ((Real.log 4+1)*(1+1/Real.log 2))*N := by
    calc
      _ = (Nat.primeCounting N : ℝ) + (Nat.primeCounting N : ℝ)*Real.log N := by ring
      _ ≤ ((Real.log 4+1)*N)/Real.log 2 + (Real.log 4+1)*N :=
        add_le_add hp'' hp
      _ = _ := by ring
  have hc : ((compositePowers N).card : ℝ) ≤ D * Real.sqrt N := by
    have hbudget := composite_power_budget N
    have hupper := hB (N : ℝ)
    have hb : B * Real.sqrt N ≤ max B 0 * Real.sqrt N :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
    apply le_of_mul_le_mul_right _ hlog2
    calc
      _ ≤ Chebyshev.psi N - Chebyshev.theta N := hbudget
      _ ≤ B * Real.sqrt N := hupper
      _ ≤ max B 0 * Real.sqrt N := hb
      _ = D * Real.sqrt N * Real.log 2 := by
        dsimp [D]
        field_simp <;> ring
  have hsqrt : 1 ≤ Real.sqrt (N : ℝ) := by
    simpa using Real.sqrt_le_sqrt hn1
  have hsquare := Real.sq_sqrt hn0
  have hlogroot := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt (N : ℝ) by linarith)
  rw [Real.log_sqrt hn0] at hlogroot
  have hlin : 1+Real.log (N : ℝ) ≤ 2*Real.sqrt N := by linarith
  have hcomp : ((compositePowers N).card : ℝ)*(1+Real.log N) ≤ 2*D*N := by
    calc
      _ ≤ D * Real.sqrt N * (1+Real.log N) :=
        mul_le_mul_of_nonneg_right hc (by linarith)
      _ ≤ D * Real.sqrt N * (2*Real.sqrt N) :=
        mul_le_mul_of_nonneg_left hlin (by positivity)
      _ = _ := by nlinarith [congrArg (fun z : ℝ => D*z) hsquare]
  have hcard : ((powersLE N).card : ℝ) ≤
      (Nat.primeCounting N : ℝ)+((compositePowers N).card : ℝ) := by
    exact_mod_cast powers_card_le N
  calc
    _ ≤ ((powersLE N).card : ℝ) * (harmonic N : ℝ) := prefix_envelope_le N
    _ ≤ ((powersLE N).card : ℝ) * (1+Real.log N) :=
      mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) (by positivity)
    _ ≤ ((Nat.primeCounting N : ℝ)+((compositePowers N).card : ℝ)) *
      (1+Real.log N) := mul_le_mul_of_nonneg_right hcard (by linarith)
    _ ≤ C*N := by dsimp [C]; rw [add_mul,add_mul]; linarith [hprime,hcomp]

theorem envelope_bounded_subsequence :
    ∃ C : ℝ, ∀ K : ℕ, ∃ n ≥ K, envelope n ≤ C := by
  obtain ⟨C,hC,N₀,hmean⟩ := envelope_mean
  refine ⟨2*C+1,?_⟩
  intro K
  let m := max K N₀+1
  have hm : 0 < m := by dsimp [m]; omega
  have hKm : K ≤ m := by dsimp [m]; omega
  have hNm : N₀ ≤ 2*m := by dsimp [m]; omega
  by_contra hn
  push Not at hn
  have hsub : Finset.Ioc m (2*m) ⊆ Finset.Icc 1 (2*m) := by
    intro n hn'
    have h' := Finset.mem_Ioc.mp hn'
    exact Finset.mem_Icc.mpr ⟨by omega,h'.2⟩
  have hblock := Finset.sum_le_sum_of_subset_of_nonneg
    (f := envelope) hsub (fun n _ _ => envelope_nonneg n)
  have hlow : (m:ℝ)*(2*C+1) ≤ ∑ n ∈ Finset.Ioc m (2*m), envelope n := by
    calc
      _ = ∑ _n ∈ Finset.Ioc m (2*m), (2*C+1) := by
        simp [show 2*m-m=m by omega,nsmul_eq_mul,mul_add]
      _ ≤ _ := Finset.sum_le_sum (fun n hn' =>
        le_of_lt (hn n (hKm.trans (Finset.mem_Ioc.mp hn').1.le)))
  have hu := hmean (2*m) hNm
  have hmr : (0:ℝ) < m := by exact_mod_cast hm
  push_cast at hu
  nlinarith

theorem no_deadline_only_divergence (F : ℕ → ℝ)
    (hF : ∀ n, F n ≤ envelope n) : ¬ Tendsto F atTop atTop := by
  intro h
  obtain ⟨C,hC⟩ := envelope_bounded_subsequence
  obtain ⟨K,hK⟩ := eventually_atTop.1 (tendsto_atTop.1 h (C+1))
  obtain ⟨n,hn,hle⟩ := hC K
  have hge := hK n hn
  linarith [hF n]

/-- Exact match to PrimeCapacity.PureWitness, with prime labels.
Even choosing all admissible pure witnesses at every endpoint cannot
prove divergence via their reciprocal deadlines alone. -/
theorem no_pure_witness_family_divergence
    (Q : ℕ → Finset ℕ) (t : ℕ → ℕ → ℕ)
    (hp : ∀ n p, p ∈ Q n → p.Prime)
    (ht : ∀ n p, p ∈ Q n →
      t n p ∈ Finset.Ico 1 n ∧ p ∣ t n p ∧
        ∀ q : ℕ, q.Prime → q ∣ t n p → q = p) :
    ¬ Tendsto (fun n => ∑ p ∈ Q n, 1/((n-t n p : ℕ) : ℝ)) atTop atTop := by
  apply no_deadline_only_divergence
  intro n
  apply deadline_sum_le_envelope
  · intro p hpQ q hqQ he
    have hqd := (ht n q hqQ).2.1
    rw [← he] at hqd
    exact ((ht n p hpQ).2.2 q (hp n q hqQ) hqd).symm
  · intro p hpQ
    have h := ht n p hpQ
    have hi := Finset.mem_Ico.mp h.1
    refine ⟨hi.1,hi.2,isPrimePow_iff_unique_prime_dvd.mpr ?_⟩
    exact ⟨p,⟨hp n p hpQ,h.2.1⟩,fun q hq => h.2.2 q hq.1 hq.2⟩

end Erdos460.DeadlineWall

#print axioms Erdos460.DeadlineWall.deadline_sum_le_envelope
#print axioms Erdos460.DeadlineWall.prefix_envelope_le
#print axioms Erdos460.DeadlineWall.composite_power_budget
#print axioms Erdos460.DeadlineWall.envelope_mean
#print axioms Erdos460.DeadlineWall.envelope_bounded_subsequence
#print axioms Erdos460.DeadlineWall.no_deadline_only_divergence

#print axioms Erdos460.DeadlineWall.no_pure_witness_family_divergence
