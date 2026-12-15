import WeightedDivisorBudget

/-! Finite rational-resonance height bound. This is the integer core of
the dyadic reciprocal estimate, including a finite logarithmic bridge.
Reuses the existing squarefree prime-product divisibility equivalence. -/
open scoped BigOperators
namespace Erdos460.Resonance

open Erdos460.WeightedDivisorBudget

private theorem dvd_product_of_witness {ι : Type*} (W : Finset ι)
    (f : ι → ℕ) {p : ℕ} (h : ∃ w ∈ W, p ∣ f w) :
    p ∣ ∏ w ∈ W, f w := by
  classical
  induction W using Finset.induction_on with
  | empty => simp at h
  | @insert w W hw ih =>
    rw [Finset.prod_insert hw]
    obtain ⟨t,ht,hd⟩ := h
    rcases Finset.mem_insert.mp ht with he | ht
    · subst t
      exact dvd_trans hd (dvd_mul_right _ _)
    · exact dvd_trans (ih ⟨t,ht,hd⟩) (dvd_mul_left _ _)

/-- Distinct primes with witnesses in a finite list of positive integers
cannot have product exceeding the product of those integers. The same
witness may serve arbitrarily many primes; no independence is needed. -/
theorem witness_height {ι : Type*} (S : Finset ℕ) (W : Finset ι)
    (f : ι → ℕ) (P H : ℕ)
    (hp : ∀ p ∈ S, p.Prime)
    (hlo : ∀ p ∈ S, P ≤ p)
    (hf : ∀ w ∈ W, 0 < f w ∧ f w ≤ H)
    (hw : ∀ p ∈ S, ∃ w ∈ W, p ∣ f w) :
    P ^ S.card ≤ H ^ W.card := by
  have hd : (∏ p ∈ S, p) ∣ ∏ w ∈ W, f w :=
    (prime_prod_dvd_iff S (∏ w ∈ W, f w) hp).mpr
      (fun p hpS => dvd_product_of_witness W f (hw p hpS))
  have hpos : 0 < ∏ w ∈ W, f w := by
    classical
    exact Finset.prod_pos (fun w hw' => (hf w hw').1)
  calc
    P ^ S.card = ∏ _p ∈ S, P := by rw [Finset.prod_const]
    _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod hlo
    _ ≤ ∏ w ∈ W, f w := Nat.le_of_dvd hpos hd
    _ ≤ ∏ _w ∈ W, H := Finset.prod_le_prod (fun w hw' => (hf w hw').2)
    _ = H ^ W.card := by rw [Finset.prod_const]

/-- A signed residual bounded by R, for a multiplier between 1 and V.
The two witnesses are represented in naturals to avoid truncation:
the height theorem separately requires R < n. -/
def Resonant (n V R p : ℕ) : Prop :=
  ∃ v : ℕ, v < V ∧ ∃ s : ℕ, s ≤ R ∧
    (p ∣ (v+1)*n+s ∨ p ∣ (v+1)*n-s)

/-- Exact integer dyadic-bin height estimate. Taking logarithms when P>1
gives |S| log P <= 2 V (R+1) log(V*n+R). This is the finite
concentration obstruction for rational resonances. -/
theorem resonance_height (n V R P : ℕ) (S : Finset ℕ)
    (hr : R < n) (hp : ∀ p ∈ S, p.Prime)
    (hlo : ∀ p ∈ S, P ≤ p)
    (hres : ∀ p ∈ S, Resonant n V R p) :
    P ^ S.card ≤ ((V*n+R)^2) ^ (V*(R+1)) := by
  let W := (Finset.range V).product (Finset.range (R+1))
  let f : ℕ × ℕ → ℕ := fun w =>
    ((w.1+1)*n+w.2)*((w.1+1)*n-w.2)
  have hc : W.card = V*(R+1) := by simp [W]
  rw [← hc]
  apply witness_height S W f P ((V*n+R)^2) hp hlo
  · intro w hw
    have hmem := Finset.mem_product.mp hw
    have hv : w.1 < V := Finset.mem_range.mp hmem.1
    have hs : w.2 ≤ R := by have := Finset.mem_range.mp hmem.2; omega
    have hmin : n ≤ (w.1+1)*n := by
      simpa using Nat.mul_le_mul_right n (show 1 ≤ w.1+1 by omega)
    have hmax : (w.1+1)*n ≤ V*n :=
      Nat.mul_le_mul_right n (by omega)
    dsimp [f]
    constructor
    · exact Nat.mul_pos (by omega) (by omega)
    · rw [pow_two]
      exact Nat.mul_le_mul (by omega) (by omega)
  · intro p hps
    obtain ⟨v,hv,s,hs,hdiv⟩ := hres p hps
    refine ⟨(v,s), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hv,Finset.mem_range.mpr (by omega)⟩, ?_⟩
    dsimp [f]
    rcases hdiv with hd | hd
    · exact dvd_trans hd (dvd_mul_right _ _)
    · exact dvd_trans hd (dvd_mul_left _ _)

/-- Logarithmic bridge from the exact integer product bound. -/
theorem resonance_log (n V R P : ℕ) (S : Finset ℕ)
    (hr : R < n) (hP : 1 < P) (hp : ∀ p ∈ S, p.Prime)
    (hlo : ∀ p ∈ S, P ≤ p)
    (hres : ∀ p ∈ S, Resonant n V R p) :
    (S.card : ℝ) * Real.log (P : ℝ) ≤
      ((V*(R+1) : ℕ) : ℝ) * (2 * Real.log ((V*n+R : ℕ) : ℝ)) := by
  have hcast : (P : ℝ)^S.card ≤
      (((V*n+R : ℕ) : ℝ)^2)^(V*(R+1)) := by
    exact_mod_cast resonance_height n V R P S hr hp hlo hres
  have hpos : (0 : ℝ) < (P : ℝ) := by
    exact_mod_cast (show 0 < P by omega)
  have hlog := Real.log_le_log (pow_pos hpos S.card) hcast
  simpa only [Real.log_pow, Nat.cast_ofNat] using hlog

/-- A weighted version avoids division by a logarithm. Every term on the
left is an actual reciprocal of a distinct prime, not a witness count. -/
theorem resonance_reciprocal (n V R P : ℕ) (S : Finset ℕ)
    (hr : R < n) (hP : 1 < P) (hp : ∀ p ∈ S, p.Prime)
    (hlo : ∀ p ∈ S, P ≤ p)
    (hres : ∀ p ∈ S, Resonant n V R p) :
    ((∑ p ∈ S, (1:ℝ)/p) * (P:ℝ)) * Real.log (P:ℝ) ≤
      ((V*(R+1) : ℕ) : ℝ) * (2 * Real.log ((V*n+R : ℕ) : ℝ)) := by
  have hmass : (∑ p ∈ S, (1:ℝ)/p) * (P:ℝ) ≤ S.card := by
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ _p ∈ S, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro p hps
        have hpp : (0:ℝ) < (p:ℝ) := by exact_mod_cast (hp p hps).pos
        have hpp' : (P:ℝ) ≤ (p:ℝ) := by exact_mod_cast hlo p hps
        calc
          (1:ℝ)/(p:ℝ) * (P:ℝ) = (P:ℝ)/(p:ℝ) := by ring
          _ ≤ 1 := (div_le_iff₀ hpp).mpr (by simpa only [one_mul] using hpp')
      _ = S.card := by simp
  have hlog : 0 ≤ Real.log (P:ℝ) :=
    (Real.log_pos (by exact_mod_cast hP : (1:ℝ) < (P:ℝ))).le
  exact (mul_le_mul_of_nonneg_right hmass hlog).trans
    (resonance_log n V R P S hr hP hp hlo hres)

/-- A real owner with p dividing n-a transfers every valid signed
rational phase of a to n. The side condition prevents a truncated
natural subtraction from introducing a spurious zero witness. -/
theorem owner_phase_transfer {n a p V R v s : ℕ}
    (ha : a ≤ n) (hpa : p ∣ n-a)
    (hv : v < V) (hs : s ≤ R)
    (hsafe : s ≤ (v+1)*a)
    (hphase : p ∣ (v+1)*a+s ∨ p ∣ (v+1)*a-s) :
    Resonant n V R p := by
  have hd : p ∣ (v+1)*(n-a) :=
    dvd_trans hpa (dvd_mul_left _ _)
  have he : (v+1)*n = (v+1)*(n-a)+(v+1)*a := by
    rw [← Nat.mul_add, Nat.sub_add_cancel ha]
  refine ⟨v,hv,s,hs,?_⟩
  rcases hphase with hplus | hminus
  · left
    rw [he, Nat.add_assoc]
    exact Nat.dvd_add hd hplus
  · right
    have he' : (v+1)*n-s = (v+1)*(n-a)+((v+1)*a-s) := by omega
    rw [he']
    exact Nat.dvd_add hd hminus

/-- Every actual collision with an earlier owner lies on its positive
prime progression. The index is bounded by the offset cutoff D. -/
theorem collision_progression {n a b p D : ℕ}
    (hb : b < a) (ha : a ≤ n) (hD : a ≤ D) (hp : 0 < p)
    (hpa : p ∣ n-a) (hpb : p ∣ n-b) :
    ∃ k ∈ Finset.range D, a = b+(k+1)*p := by
  have he : n-b-(n-a) = a-b := by omega
  have hd : p ∣ a-b := by
    simpa only [he] using Nat.dvd_sub hpb hpa
  obtain ⟨t,ht⟩ := hd
  have htpos : 0 < t := by
    by_contra h
    have hz : t = 0 := by omega
    simp [hz] at ht
    omega
  have hmul : t ≤ p*t := by
    simpa using Nat.mul_le_mul_right t (show 1 ≤ p by omega)
  have hte : t-1+1 = t := by omega
  refine ⟨t-1, Finset.mem_range.mpr (by omega), ?_⟩
  rw [hte, Nat.mul_comm t p]
  omega

noncomputable def harmonic (D : ℕ) : ℝ :=
  ∑ k ∈ Finset.range D, (1:ℝ)/((k+1:ℕ):ℝ)

noncomputable def collisionLoad (b p K : ℕ) : ℝ :=
  ∑ k ∈ Finset.range K, (1:ℝ)/((b+(k+1)*p:ℕ):ℝ)

/-- A single owner-prime progression has reciprocal load at most H_D/p.
The cutoff K may depend on the prime; overcounting only helps the upper bound. -/
theorem collisionLoad_le {b p K D : ℕ} (hp : 0 < p) (hK : K ≤ D) :
    collisionLoad b p K ≤ harmonic D / (p:ℝ) := by
  unfold collisionLoad harmonic
  have hpr : (0:ℝ) < (p:ℝ) := by exact_mod_cast hp
  calc
    _ ≤ ∑ k ∈ Finset.range K, ((1:ℝ)/((k+1:ℕ):ℝ))/(p:ℝ) := by
      apply Finset.sum_le_sum
      intro k _
      rw [div_div]
      apply one_div_le_one_div_of_le
      · positivity
      · push_cast
        exact le_add_of_nonneg_left (Nat.cast_nonneg b)
    _ ≤ ∑ k ∈ Finset.range D, ((1:ℝ)/((k+1:ℕ):ℝ))/(p:ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hK)
      intro k _ _
      positivity
    _ = _ := by rw [Finset.sum_div]

/-- The total incidence mass of resonant blockers satisfies the same
height inequality multiplied by H_D. Distinct rejected offsets have no
greater mass than the incidence sum when each is assigned a blocker.
No assertion is made that removing these blockers preserves greedy choices. -/
theorem resonance_collision_load (n V R P D : ℕ) (S : Finset ℕ)
    (b K : ℕ → ℕ) (hr : R < n) (hP : 1 < P)
    (hp : ∀ p ∈ S, p.Prime) (hlo : ∀ p ∈ S, P ≤ p)
    (hres : ∀ p ∈ S, Resonant n V R p) (hK : ∀ p ∈ S, K p ≤ D) :
    ((∑ p ∈ S, collisionLoad (b p) p (K p)) * (P:ℝ)) * Real.log (P:ℝ) ≤
      harmonic D * (((V*(R+1) : ℕ) : ℝ) * (2 * Real.log ((V*n+R : ℕ) : ℝ))) := by
  have hload : (∑ p ∈ S, collisionLoad (b p) p (K p)) ≤
      harmonic D * (∑ p ∈ S, (1:ℝ)/p) := by
    calc
      _ ≤ ∑ p ∈ S, harmonic D / (p:ℝ) :=
        Finset.sum_le_sum (fun p hps => collisionLoad_le (hp p hps).pos (hK p hps))
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        ring
  have hh : 0 ≤ harmonic D := by
    unfold harmonic
    exact Finset.sum_nonneg (fun _ _ => by positivity)
  have hlog : 0 ≤ Real.log (P:ℝ) :=
    (Real.log_pos (by exact_mod_cast hP : (1:ℝ) < (P:ℝ))).le
  calc
    _ ≤ ((harmonic D * (∑ p ∈ S, (1:ℝ)/p)) * (P:ℝ)) * Real.log (P:ℝ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hload (Nat.cast_nonneg P)) hlog
    _ = harmonic D * (((∑ p ∈ S, (1:ℝ)/p) * (P:ℝ)) * Real.log (P:ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (resonance_reciprocal n V R P S hr hP hp hlo hres) hh

/-- The incidence sum dominates the weight of distinct covered offsets.
Choice is used only to select a preimage for each actual offset. Overlaps
between prime progressions are not counted twice on the left. -/
theorem distinct_cover_le (T S : Finset ℕ) (b : ℕ → ℕ) (D : ℕ)
    (hcover : ∀ a ∈ T, ∃ p ∈ S, ∃ k ∈ Finset.range D,
      a = b p+(k+1)*p) :
    (∑ a ∈ T, (1:ℝ)/a) ≤ ∑ p ∈ S, collisionLoad (b p) p D := by
  classical
  let U := S.product (Finset.range D)
  let F : ℕ × ℕ → ℕ := fun z => b z.1+(z.2+1)*z.1
  have hc : ∀ a ∈ T, ∃ z ∈ U, a = F z := by
    intro a ha
    obtain ⟨p,hp,k,hk,he⟩ := hcover a ha
    exact ⟨(p,k),Finset.mem_product.mpr ⟨hp,hk⟩,he⟩
  let e : ℕ → ℕ × ℕ := fun a =>
    if ha : a ∈ T then Classical.choose (hc a ha) else (0,0)
  have he : ∀ a ∈ T, e a ∈ U ∧ a = F (e a) := by
    intro a ha
    simpa only [e,dite_eq_left ha] using Classical.choose_spec (hc a ha)
  have hinj : Set.InjOn e (T : Set ℕ) := by
    intro a ha c hc' hh
    calc
      a = F (e a) := (he a ha).2
      _ = F (e c) := congrArg F hh
      _ = c := (he c hc').2.symm
  have hsub : T.image e ⊆ U := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
    exact (he a ha).1
  calc
    _ ≤ ∑ z ∈ U, (1:ℝ)/(F z : ℝ) := by
      apply Finset.sum_le_sum_of_injOn e hinj hsub
      · intro a ha
        rw [← (he a ha).2]
      · intro z _ _
        positivity
    _ = _ := by
      dsimp [U, F, collisionLoad]
      rw [Finset.sum_product]

/-- Explicit bridge to the arithmetic of actual rejected offsets.
Every member of T has an earlier owner b(p) sharing a prime p in S.
The assumptions do not require independence, or disjoint progressions.
They hold for the subcollection of greedy rejections with such witnesses
after fixing the unique owner of each blocking prime. -/
theorem distinct_resonant_rejections (n V R P D : ℕ)
    (T S : Finset ℕ) (b : ℕ → ℕ)
    (hr : R < n) (hP : 1 < P) (hp : ∀ p ∈ S, p.Prime)
    (hlo : ∀ p ∈ S, P ≤ p)
    (hres : ∀ p ∈ S, Resonant n V R p)
    (hcut : ∀ a ∈ T, a ≤ n ∧ a ≤ D)
    (hblock : ∀ a ∈ T, ∃ p ∈ S, b p < a ∧ p ∣ n-a ∧ p ∣ n-b p) :
    ((∑ a ∈ T, (1:ℝ)/a) * (P:ℝ)) * Real.log (P:ℝ) ≤
      harmonic D * (((V*(R+1) : ℕ) : ℝ) * (2 * Real.log ((V*n+R : ℕ) : ℝ))) := by
  have hcover : ∀ a ∈ T, ∃ p ∈ S, ∃ k ∈ Finset.range D,
      a = b p+(k+1)*p := by
    intro a ha
    obtain ⟨p,hps,hba,hpa,hpb⟩ := hblock a ha
    obtain ⟨k,hk,he⟩ := collision_progression hba (hcut a ha).1
      (hcut a ha).2 (hp p hps).pos hpa hpb
    exact ⟨p,hps,k,hk,he⟩
  have hl : 0 ≤ Real.log (P:ℝ) :=
    (Real.log_pos (by exact_mod_cast hP : (1:ℝ) < (P:ℝ))).le
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (distinct_cover_le T S b D hcover)
      (Nat.cast_nonneg P)) hl).trans
    (resonance_collision_load n V R P D S b (fun _ => D)
      hr hP hp hlo hres (fun _ _ => le_rfl))

end Erdos460.Resonance

#print axioms Erdos460.Resonance.witness_height
#print axioms Erdos460.Resonance.resonance_height

#print axioms Erdos460.Resonance.resonance_log
#print axioms Erdos460.Resonance.resonance_reciprocal
#print axioms Erdos460.Resonance.owner_phase_transfer

#print axioms Erdos460.Resonance.collision_progression
#print axioms Erdos460.Resonance.collisionLoad_le
#print axioms Erdos460.Resonance.resonance_collision_load

#print axioms Erdos460.Resonance.distinct_cover_le
#print axioms Erdos460.Resonance.distinct_resonant_rejections
