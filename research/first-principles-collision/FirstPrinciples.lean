import Mathlib

set_option warningAsError true
set_option maxHeartbeats 2000000
open scoped BigOperators
namespace Erdos460.FirstPrinciples

/-- The anchor is included, and offsets outside the strict domain are false. -/
def A (n d : ℕ) : Prop :=
  d < n ∧ ∀ a, (ha : a < d) → A n a → Nat.Coprime (n-d) (n-a)
termination_by d

/-- The unanchored scan starts at positive offset one. -/
def U (n d : ℕ) : Prop :=
  0 < d ∧ d < n ∧ ∀ a, (ha : a < d) → U n a → Nat.Coprime (n-d) (n-a)
termination_by d

theorem anchor_zero {n : ℕ} (hn : 0 < n) : A n 0 := by
  rw [A]
  exact ⟨hn, fun a ha => by omega⟩

theorem shift (n a : ℕ) : U (n+1) (a+1) ↔ A n a := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    rw [U, A]
    constructor
    · rintro ⟨_,ha,h⟩
      refine ⟨by omega, ?_⟩
      intro b hb hB
      have h' := h (b+1) (by omega) ((ih b hb).mpr hB)
      simpa using h'
    · rintro ⟨ha,h⟩
      refine ⟨by omega, by omega, ?_⟩
      intro b hb hB
      have hp : 0 < b := by rw [U] at hB; exact hB.1
      have he : b = (b-1)+1 := by omega
      have hB' : U (n+1) ((b-1)+1) := he ▸ hB
      have h' := h (b-1) (by omega) ((ih (b-1) (by omega)).mp hB')
      have he₁ : n+1-(a+1)=n-a := by omega
      have he₂ : n+1-b=n-(b-1) := by omega
      rwa [he₁,he₂]

theorem rejected_has_earlier_prime {n a : ℕ} (ha : a < n) (h : ¬ A n a) :
    ∃ b < a, A n b ∧ ∃ p, p.Prime ∧ p ∣ n-a ∧ p ∣ n-b := by
  classical
  by_contra! hbad
  apply h
  rw [A]
  refine ⟨ha,?_⟩
  intro b hb hB
  by_contra hc
  obtain ⟨p,hp,hpa,hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  exact hbad b hb hB p hp hpa hpb

/-- Every earlier occurrence of a later owner's prime needs an exclusion
by a prime absent from that owner. -/
theorem earlier_exclusion {n b c p : ℕ} (hB : A n b) (hc : c < b)
    (hp : p.Prime) (hpb : p ∣ n-b) (hpc : p ∣ n-c) :
    ∃ d < c, A n d ∧ ∃ q, q.Prime ∧ q ∣ n-c ∧ q ∣ n-d ∧ ¬ q ∣ n-b := by
  have hbn := (A.eq_1 n b ▸ hB).1
  have hnot : ¬ A n c := by
    intro hC
    rw [A] at hB
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hpb,hpc⟩) (hB.2 c hc hC)
  obtain ⟨d,hd,hD,q,hq,hqc,hqd⟩ := rejected_has_earlier_prime (by omega) hnot
  refine ⟨d,hd,hD,q,hq,hqc,hqd,?_⟩
  intro hqb
  rw [A] at hB
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,hq,hqb,hqd⟩) (hB.2 d (by omega) hD)

def Rough (n a F : ℕ) : Prop := ∀ p, p.Prime → p ∣ n-a → F*a < p

theorem deep_forced {n a F : ℕ} (ha : a < n) (hF : 1 ≤ F)
    (h : Rough n a F) : A n a := by
  rw [A]
  refine ⟨ha,?_⟩
  intro b hb _
  by_contra hc
  obtain ⟨p,hp,hpa,hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have hgap := Nat.dvd_sub hpb hpa
  rw [show n-b-(n-a)=a-b by omega] at hgap
  have hle := Nat.le_of_dvd (by omega : 0 < a-b) hgap
  have hm := Nat.mul_le_mul_right a hF
  have h' := h p hp hpa
  omega

/-- Any non-anchor selected offset avoids all small anchor prime factors. -/
theorem smooth_prefix {n a D : ℕ} {M : Finset ℕ}
    (ha : 0 < a) (haD : a ≤ D) (hA : A n a)
    (hmask : ∀ p, p.Prime → p ≤ D → p ∉ M → p ∣ n) :
    ∀ p, p.Prime → p ∣ a → p ∈ M := by
  intro p hp hpa
  by_contra hnot
  have hle := Nat.le_of_dvd ha hpa
  have hn := hmask p hp (hle.trans haD) hnot
  have hmark := Nat.dvd_sub hn hpa
  rw [A] at hA
  have hzero := anchor_zero (by omega : 0 < n)
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hmark,hn⟩) (hA.2 0 ha hzero)

/-- Exact semiprime-residue identity; no equidistribution assumption. -/
theorem pair_residue {n b p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hbn : b ≤ n) (hb : b < 2*p)
    (hpd : p ∣ n-b) (hqd : q ∣ n-b) : n % (p*q) = b := by
  have hcop : p.Coprime q := hp.coprime_iff_not_dvd.mpr (by
    intro hd
    have he := (hq.dvd_iff_eq hp.ne_one).mp hd
    omega)
  have hd := hcop.mul_dvd_of_dvd_of_dvd hpd hqd
  obtain ⟨k,hk⟩ := hd
  have hn : n = b + (p*q)*k := by omega
  have hq2 := hq.two_le
  have hmul := Nat.mul_le_mul_left p hq2
  have hlt : b < p*q := by omega
  calc
    n % (p*q) = (b+(p*q)*k) % (p*q) := by rw [hn]
    _ = b := by simp [Nat.add_mod, Nat.mod_eq_of_lt hlt]

noncomputable def w (b p : ℕ) : ℝ := 1 / ((b:ℝ) + 2*(p:ℝ))
noncomputable def fibre (b : ℕ) (T : Finset ℕ) : ℝ := ∑ p ∈ T, w b p
noncomputable def collision (b : ℕ) (T : Finset ℕ) : ℝ :=
  ∑ p ∈ T, ∑ q ∈ T, if q=p then 0 else (b:ℝ)*w b p*w b q

theorem fibre_square_le (b : ℕ) (T : Finset ℕ) (hb : 0 < b)
    (hgap : ∀ p ∈ T, 2*b < b+2*p) :
    (b:ℝ)*(fibre b T)^2 ≤ fibre b T/2+collision b T := by
  classical
  have hratio (p : ℕ) (hp : p ∈ T) : (b:ℝ)*w b p ≤ 1/2 := by
    have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
    have h' : (2:ℝ)*(b:ℝ) < (b:ℝ)+2*(p:ℝ) := by exact_mod_cast hgap p hp
    unfold w
    rw [mul_one_div]
    apply (div_le_iff₀ (by positivity : 0 < (b:ℝ)+2*(p:ℝ))).2
    linarith
  have he : (b:ℝ)*(fibre b T)^2 =
      ∑ p ∈ T, ∑ q ∈ T, (b:ℝ)*w b p*w b q := by
    unfold fibre
    rw [pow_two,Finset.sum_mul_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    ring
  rw [he]
  calc
    _ ≤ ∑ p ∈ T, ∑ q ∈ T, ((if q=p then w b p/2 else 0) +
        (if q=p then 0 else (b:ℝ)*w b p*w b q)) := by
      apply Finset.sum_le_sum
      intro p hp
      apply Finset.sum_le_sum
      intro q hq
      by_cases h : q=p
      · subst q
        simp only [ite_true,add_zero]
        have hw : 0 ≤ w b p := by unfold w; positivity
        have hh := mul_le_mul_of_nonneg_right (hratio p hp) hw
        linarith
      · simp [h]
    _ = fibre b T/2+collision b T := by
      unfold fibre collision
      simp only [Finset.sum_add_distrib]
      have h : (∑ p ∈ T, ∑ q ∈ T, if q=p then w b p/2 else 0) =
          (∑ p ∈ T, w b p)/2 := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro p hp
        simp [hp]
      rw [h]

/-- The weighted Cauchy--Schwarz core of the same-endpoint collision bound.
The collision is ordered, so distinct unordered pairs are counted twice. -/
theorem weighted_collision (O : Finset ℕ) (T : ℕ → Finset ℕ)
    (hb : ∀ b ∈ O, 0 < b)
    (hgap : ∀ b ∈ O, ∀ p ∈ T b, 2*b < b+2*p) :
    (∑ b ∈ O, fibre b (T b))^2 ≤
    (∑ b ∈ O, (1:ℝ)/(b:ℝ)) *
      ((∑ b ∈ O, fibre b (T b))/2 + ∑ b ∈ O, collision b (T b)) := by
  let f : ℕ → ℝ := fun b => (Real.sqrt (b:ℝ))⁻¹
  let g : ℕ → ℝ := fun b => Real.sqrt (b:ℝ) * fibre b (T b)
  have hf : (∑ b ∈ O, f b ^ 2) = ∑ b ∈ O, (1:ℝ)/(b:ℝ) := by
    apply Finset.sum_congr rfl
    intro b hB
    dsimp [f]
    rw [inv_pow,Real.sq_sqrt (by positivity : 0 ≤ (b:ℝ)),one_div]
  have hg : (∑ b ∈ O, g b ^ 2) = ∑ b ∈ O, (b:ℝ)*(fibre b (T b))^2 := by
    apply Finset.sum_congr rfl
    intro b hB
    dsimp [g]
    rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ (b:ℝ))]
  have hfg : (∑ b ∈ O, f b*g b) = ∑ b ∈ O, fibre b (T b) := by
    apply Finset.sum_congr rfl
    intro b hB
    have hp : 0 < (b:ℝ) := by exact_mod_cast hb b hB
    have hs : Real.sqrt (b:ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hp)
    dsimp [f,g]
    rw [← mul_assoc,inv_mul_cancel₀ hs,one_mul]
  have hc := Finset.sum_mul_sq_le_sq_mul_sq O f g
  rw [hfg,hf,hg] at hc
  apply hc.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ b ∈ O, (fibre b (T b)/2 + collision b (T b)) :=
      Finset.sum_le_sum fun b hB => fibre_square_le b (T b) (hb b hB) (hgap b hB)
    _ = _ := by rw [Finset.sum_add_distrib,Finset.sum_div]

/-- Formal targets: all use the same strict endpoint. -/
noncomputable def mass (n : ℕ) (B : ℕ → Prop) : ℝ := by
  classical
  exact ∑ k ∈ Finset.range (n-1), if B (k+1) then (1:ℝ)/((k+1:ℕ):ℝ) else 0
noncomputable def S (n : ℕ) : ℝ := mass n (A n)
noncomputable def US (n : ℕ) : ℝ := mass n (U n)
noncomputable def T (n : ℕ) : ℝ := mass n (fun a => a*a<n ∧ Rough n a 1)
noncomputable def lower (n Y L : ℕ) : ℝ := mass n (fun a => Y<a ∧ a<L ∧ a*a<n ∧ A n a)
noncomputable def deep (n L F : ℕ) : ℝ := mass n (fun a => L≤a ∧ a*a<n ∧ Rough n a F)
noncomputable def joint (n Y L F : ℕ) : ℝ := lower n Y L + deep n L F

def Diverges (f : ℕ → ℝ) : Prop := ∀ C : ℝ, ∃ N : ℕ, ∀ n ≥ N, C < f n
def BoundedCofinal (f : ℕ → ℝ) : Prop := ∃ C : ℝ, ∀ N : ℕ, ∃ n ≥ N, f n ≤ C
def AnchoredConjecture : Prop := Diverges S
def UnanchoredConjecture : Prop := Diverges US
def ForcedConjecture : Prop := Diverges T
def JointConjecture (Y L F : ℕ → ℕ) : Prop := Diverges (fun n => joint n (Y n) (L n) (F n))
noncomputable def primorial (y : ℕ) : ℕ := ∏ p ∈ (Finset.range (y+1)).filter Nat.Prime, p
def PrimorialConjecture : Prop := Diverges (fun y => S (primorial y))

theorem divergence_iff_no_bounded (f : ℕ → ℝ) : Diverges f ↔ ¬ BoundedCofinal f := by
  unfold Diverges BoundedCofinal
  push Not
  rfl

theorem forced_le_S (n : ℕ) : T n ≤ S n := by
  classical
  unfold T S mass
  apply Finset.sum_le_sum
  intro k hk
  by_cases h : (k+1)*(k+1)<n ∧ Rough n (k+1) 1
  · have hA := deep_forced (show k+1<n by have := Finset.mem_range.mp hk; omega) le_rfl h.2
    simp [h,hA]
  · simp only [h,ite_false]
    split <;> positivity

theorem joint_le_S (n Y L F : ℕ) (hF : 1≤F) : joint n Y L F ≤ S n := by
  classical
  unfold joint lower deep S mass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k hk
  have hn : k+1<n := by have := Finset.mem_range.mp hk; omega
  by_cases hl : Y<k+1 ∧ k+1<L ∧ (k+1)*(k+1)<n ∧ A n (k+1)
  · have hd : ¬ (L≤k+1 ∧ (k+1)*(k+1)<n ∧ Rough n (k+1) F) := fun h => by omega
    rw [ite_eq_left hl, ite_eq_right hd, ite_eq_left hl.2.2.2, add_zero]
  · by_cases hd : L≤k+1 ∧ (k+1)*(k+1)<n ∧ Rough n (k+1) F
    · have hA := deep_forced hn hF hd.2.2
      rw [ite_eq_right hl, ite_eq_left hd, ite_eq_left hA, zero_add]
    · simp only [hl,hd,ite_false,zero_add]
      split <;> positivity

noncomputable def aged (n : ℕ) : ℝ := by
  classical
  exact ∑ k ∈ Finset.range (n-1), if A n (k+1) then (1:ℝ)/((k+2:ℕ):ℝ) else 0

theorem shifted_weight_identity (n : ℕ) (hn : 0<n) : US (n+1) = aged n+1 := by
  classical
  unfold US mass aged
  rw [show n+1-1=(n-1)+1 by omega,Finset.sum_range_succ']
  simp [shift,anchor_zero hn,Nat.add_assoc]

private theorem aging_telescopes (D : ℕ) :
    (∑ k ∈ Finset.range D, ((1:ℝ)/((k+1:ℕ):ℝ) - 1/((k+2:ℕ):ℝ))) =
      1 - 1/((D+1:ℕ):ℝ) := by
  induction D with
  | zero => norm_num
  | succ d ih =>
    rw [Finset.sum_range_succ,ih]
    ring

theorem shifted_weight_bounds (n : ℕ) (hn : 0<n) : S n ≤ US (n+1) ∧ US (n+1) ≤ S n+1 := by
  classical
  have haged : aged n ≤ S n := by
    unfold aged S mass
    apply Finset.sum_le_sum
    intro k hk
    by_cases h : A n (k+1)
    · simp only [h,ite_true]
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast (show k+1≤k+2 by omega)
    · simp [h]
  have hdiff : S n-aged n ≤ 1 := by
    unfold S mass aged
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ k ∈ Finset.range (n-1), ((1:ℝ)/((k+1:ℕ):ℝ) - 1/((k+2:ℕ):ℝ)) := by
        apply Finset.sum_le_sum
        intro k hk
        by_cases h : A n (k+1)
        · simp [h]
        · simp only [h,ite_false,sub_self]
          apply sub_nonneg.mpr
          apply one_div_le_one_div_of_le (by positivity)
          exact_mod_cast (show k+1≤k+2 by omega)
      _ = 1-1/(((n-1)+1:ℕ):ℝ) := aging_telescopes _
      _ ≤ 1 := by
        have : 0 ≤ (1:ℝ)/(((n-1)+1:ℕ):ℝ) := by positivity
        linarith
  rw [shifted_weight_identity n hn]
  constructor <;> linarith

theorem anchored_iff_unanchored : AnchoredConjecture ↔ UnanchoredConjecture := by
  constructor
  · intro h C
    obtain ⟨N,hN⟩ := h C
    refine ⟨max N 1+1,?_⟩
    intro m hm
    have hw := (shifted_weight_bounds (m-1) (by omega)).1
    rw [show m-1+1=m by omega] at hw
    exact (hN (m-1) (by omega)).trans_le hw
  · intro h C
    obtain ⟨N,hN⟩ := h (C+1)
    refine ⟨max N 1,?_⟩
    intro n hn
    have hw := (shifted_weight_bounds n (by omega)).2
    have hs := hN (n+1) (by omega)
    linarith

theorem forced_implies_full (h : ForcedConjecture) : AnchoredConjecture := by
  intro C
  obtain ⟨N,hN⟩ := h C
  exact ⟨N,fun n hn => (hN n hn).trans_le (forced_le_S n)⟩

/-- Independent executable chronological controls, strict domain. -/
def replay (n D : ℕ) : List ℕ :=
  (List.range (min n (D+1))).foldl (fun s a =>
    if s.all (fun b => decide (Nat.Coprime (n-a) (n-b))) then s++[a] else s) []
theorem controls :
    replay 8 7 = [0,1,3,5,7] ∧
    replay 316 15 = [0,1,3,5,9] ∧
    replay 2592 29 = [0,1,5,7,11,13,19,23,25] ∧
    replay 30 30 = replay 30 29 := by decide

#print axioms anchor_zero
#print axioms shift
#print axioms rejected_has_earlier_prime
#print axioms earlier_exclusion
#print axioms deep_forced
#print axioms smooth_prefix
#print axioms pair_residue
#print axioms fibre_square_le
#print axioms weighted_collision
#print axioms divergence_iff_no_bounded
#print axioms forced_le_S
#print axioms joint_le_S
#print axioms shifted_weight_identity
#print axioms shifted_weight_bounds
#print axioms anchored_iff_unanchored
#print axioms forced_implies_full
#print axioms controls
/-- The arithmetic candidate predicate retains the strict square-root cutoff. -/
def Candidate (n L D a : ℕ) : Prop :=
  0<a ∧ a<n ∧ L≤a ∧ a≤D ∧ a*a<n ∧
    ∀ p, p.Prime → p ∣ n-a → a<4*p

structure ValidFibre (n L D b p : ℕ) : Prop where
  prime : p.Prime
  dvd : p ∣ n-b
  gap : 2*b < b+2*p
  candidate : Candidate n L D (b+2*p)

noncomputable def rows (O : Finset ℕ) (T : ℕ → Finset ℕ) :
    Finset (Σ _ : ℕ, ℕ × ℕ) := by
  classical
  exact O.sigma (fun b => ((T b) ×ˢ (T b)).filter fun z => z.1 ≠ z.2)

theorem mem_rows {O : Finset ℕ} {T : ℕ → Finset ℕ} {x : Σ _ : ℕ, ℕ × ℕ} :
    x ∈ rows O T ↔ x.1 ∈ O ∧ x.2.1 ∈ T x.1 ∧ x.2.2 ∈ T x.1 ∧ x.2.1 ≠ x.2.2 := by
  classical
  simp [rows,and_assoc]

theorem rows_sum (O : Finset ℕ) (T : ℕ → Finset ℕ) :
    (∑ b ∈ O, collision b (T b)) =
    ∑ x ∈ rows O T, (x.1:ℝ)*w x.1 x.2.1*w x.1 x.2.2 := by
  classical
  unfold rows collision
  rw [Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro b hb
  rw [Finset.sum_filter,Finset.sum_product]
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro q hq
  by_cases h : q=p
  · subst q
    simp
  · simp [h,Ne.symm h]

def PairEligible (n L D : ℕ) (z : ℕ × ℕ) : Prop :=
  let b := n % (z.1*z.2)
  z.1.Prime ∧ z.2.Prime ∧ z.1 ≠ z.2 ∧ 0<b ∧
    2*b<b+2*z.1 ∧ 2*b<b+2*z.2 ∧
    Candidate n L D (b+2*z.1) ∧ Candidate n L D (b+2*z.2)

noncomputable def arithmeticRows (n L D : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact ((Finset.range (D+1)) ×ˢ (Finset.range (D+1))).filter (PairEligible n L D)

noncomputable def bill (n L D : ℕ) : ℝ :=
  ∑ z ∈ arithmeticRows n L D,
    let b := n%(z.1*z.2)
    (b:ℝ)*w b z.1*w b z.2

theorem residue_of_row {n L D : ℕ} {O : Finset ℕ} {T : ℕ → Finset ℕ}
    (hO : ∀ b ∈ O, 0<b ∧ b<n)
    (hT : ∀ b ∈ O, ∀ p ∈ T b, ValidFibre n L D b p)
    {x : Σ _ : ℕ, ℕ × ℕ} (hx : x ∈ rows O T) :
    n%(x.2.1*x.2.2)=x.1 := by
  obtain ⟨hb,hp,hq,hne⟩ := mem_rows.mp hx
  have hp' := hT x.1 hb x.2.1 hp
  have hq' := hT x.1 hb x.2.2 hq
  have hbn := (hO x.1 hb).2
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · exact pair_residue hp'.prime hq'.prime hlt hbn.le (by have := hp'.gap; omega) hp'.dvd hq'.dvd
  · rw [Nat.mul_comm]
    exact pair_residue hq'.prime hp'.prime hlt hbn.le (by have := hq'.gap; omega) hq'.dvd hp'.dvd

theorem arithmetic_collision_le {n L D : ℕ} {O : Finset ℕ} {T : ℕ → Finset ℕ}
    (hO : ∀ b ∈ O, 0<b ∧ b<n)
    (hT : ∀ b ∈ O, ∀ p ∈ T b, ValidFibre n L D b p) :
    (∑ b ∈ O, collision b (T b)) ≤ bill n L D := by
  classical
  rw [rows_sum]
  unfold bill
  apply Finset.sum_le_sum_of_injOn (fun x : Σ _ : ℕ, ℕ × ℕ => x.2)
  · intro x hx y hy he
    have hxr := residue_of_row hO hT hx
    have hyr := residue_of_row hO hT hy
    cases x with
    | mk b pq =>
      cases y with
      | mk c rs =>
        change pq=rs at he
        subst rs
        have hbc : b=c := hxr.symm.trans hyr
        subst c
        rfl
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hb,hp,hq,hne⟩ := mem_rows.mp hx
    have hp' := hT x.1 hb x.2.1 hp
    have hq' := hT x.1 hb x.2.2 hq
    have hr := residue_of_row hO hT hx
    have hpD := hp'.candidate.2.2.2.1
    have hqD := hq'.candidate.2.2.2.1
    simp only [arithmeticRows,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
    refine ⟨⟨by omega,by omega⟩,?_⟩
    unfold PairEligible
    dsimp only
    rw [hr]
    exact ⟨hp'.prime,hq'.prime,hne,(hO x.1 hb).1,hp'.gap,hq'.gap,hp'.candidate,hq'.candidate⟩
  · intro x hx
    dsimp only
    rw [residue_of_row hO hT hx]
  · intro z hz _
    dsimp only
    unfold w
    positivity

theorem selected_owner_budget {n : ℕ} {O : Finset ℕ}
    (hO : ∀ b ∈ O, 0<b ∧ b<n ∧ A n b) :
    (∑ b ∈ O, (1:ℝ)/(b:ℝ)) ≤ S n := by
  classical
  unfold S mass
  apply Finset.sum_le_sum_of_injOn (fun b => b-1)
  · intro a ha b hb he
    have hA := (hO a ha).1
    have hB := (hO b hb).1
    change a-1=b-1 at he
    omega
  · intro k hk
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hk
    apply Finset.mem_range.mpr
    have h := hO b hb
    omega
  · intro b hb
    have h := hO b hb
    have he : b-1+1=b := by omega
    rw [he,ite_eq_left h.2.2]
  · intro k hk _
    split <;> positivity

/-- Complete finite bridge to the arithmetic semiprime-residue bill.
No distributional or height-uniform estimate enters this theorem. -/
theorem actual_collision_bound {n L D : ℕ} {O : Finset ℕ} {T : ℕ → Finset ℕ}
    (hO : ∀ b ∈ O, 0<b ∧ b<n ∧ A n b)
    (hT : ∀ b ∈ O, ∀ p ∈ T b, ValidFibre n L D b p) :
    (∑ b ∈ O, fibre b (T b))^2 ≤ S n *
      ((∑ b ∈ O, fibre b (T b))/2 + bill n L D) := by
  have h := weighted_collision O T (fun b hb => (hO b hb).1)
    (fun b hb p hp => (hT b hb p hp).gap)
  have hv := arithmetic_collision_le (fun b hb => ⟨(hO b hb).1,(hO b hb).2.1⟩) hT
  have hs := selected_owner_budget hO
  apply h.trans
  apply mul_le_mul hs (add_le_add_right hv _)
  · unfold fibre collision w
    positivity
  · unfold S mass
    positivity

/-- Explicit high-prefix witness on every sufficiently long integer residue mask. -/
theorem lifted_prime_selected {Q r D p : ℕ} (hr : 2≤r) (hp : p.Prime) (hrp : r<p)
    (hD : r+p≤D) (hn : D<Q+r)
    (hQ : ∀ q, q.Prime → q≤D → q∣Q) : A (Q+r) (r+p) := by
  have hreject : ¬ A (Q+r) r := by
    intro hA
    have hq : (Nat.minFac r).Prime := Nat.minFac_prime (by omega)
    have hqr := Nat.minFac_dvd r
    have hqD := (Nat.le_of_dvd (by omega : 0<r) hqr).trans (by omega : r≤D)
    have hqQ := hQ _ hq hqD
    have hqn := Nat.dvd_add hqQ hqr
    have hmark : Nat.minFac r ∣ Q+r-r := by simpa using hqQ
    rw [A] at hA
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨_,hq,hmark,hqn⟩)
      (hA.2 0 (by omega) (anchor_zero (by omega)))
  rw [A]
  refine ⟨by omega,?_⟩
  intro b hb hB
  by_contra hc
  obtain ⟨q,hq,hqa,hqb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have hgap := Nat.dvd_sub hqb hqa
  rw [show Q+r-b-(Q+r-(r+p))=r+p-b by omega] at hgap
  have hqD := (Nat.le_of_dvd (by omega : 0<r+p-b) hgap).trans (by omega : r+p-b≤D)
  have hqQ := hQ q hq hqD
  have hqp := Nat.dvd_sub hqQ hqa
  rw [show Q-(Q+r-(r+p))=p by omega] at hqp
  have he := (hp.dvd_iff_eq hq.ne_one).mp hqp
  subst q
  obtain ⟨k,hk⟩ := hgap
  have hkpos : 0<k := by
    by_contra! h
    have hz : k=0 := by omega
    simp [hz] at hk
    omega
  have hklt : k<2 := by
    by_contra! h
    have hm := Nat.mul_le_mul_left p h
    omega
  have hk1 : k=1 := by omega
  rw [hk1,Nat.mul_one] at hk
  have hbr : b=r := by omega
  exact hreject (hbr ▸ hB)

#print axioms mem_rows
#print axioms rows_sum
#print axioms residue_of_row
#print axioms arithmetic_collision_le
#print axioms selected_owner_budget
#print axioms actual_collision_bound
#print axioms lifted_prime_selected


end Erdos460.FirstPrinciples

