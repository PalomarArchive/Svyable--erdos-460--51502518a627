module
public import ConsolidatedSieve

@[expose] public section

open scoped BigOperators
namespace Erdos460.CRTTransport
open Erdos460.SieveCounts Erdos460.UnequalCutoff
open Erdos460.WeightedDivisorBudget

/-- Squarefree modulus of the finite prime-coordinate space. -/
def modulus (Q : Finset ℕ) : ℕ := ∏ q ∈ Q, q

/-- The actual integer-to-residue map. -/
def residues (Q : Finset ℕ) (n : ℕ) : Q → ℕ :=
  fun q => n % q.val

theorem modulus_pos (Q : Finset ℕ) (hp : ∀ q ∈ Q, q.Prime) :
    0 < modulus Q := by
  unfold modulus
  apply Finset.prod_pos
  intro q hq
  exact (hp q hq).pos

theorem card_assignments_eq_modulus (Q : Finset ℕ) :
    (assignments Q).card = modulus Q := by
  rw [card_assignments]
  exact Finset.prod_coe_sort Q (fun q => q)

theorem residues_mem (Q : Finset ℕ) (hp : ∀ q ∈ Q, q.Prime) (n : ℕ) :
    residues Q n ∈ assignments Q := by
  apply Fintype.mem_piFinset.mpr
  intro q
  exact Finset.mem_range.mpr (Nat.mod_lt n (hp q.val q.property).pos)

/-- Injectivity on a complete period follows from divisibility of the
difference by every prime, not from an assumed CRT bijection. -/
theorem residues_injOn (Q : Finset ℕ) (hp : ∀ q ∈ Q, q.Prime) :
    Set.InjOn (residues Q) (↑(Finset.range (modulus Q)) : Set ℕ) := by
  have forward : ∀ a b : ℕ, a ≤ b → b < modulus Q →
      residues Q a = residues Q b → a = b := by
    intro a b hab hb he
    have hd : modulus Q ∣ b-a := by
      unfold modulus
      apply (prime_prod_dvd_iff Q (b-a) hp).mpr
      intro q hq
      have h := congrFun he (⟨q,hq⟩ : Q)
      exact (Nat.modEq_iff_dvd' hab).mp h
    by_contra hne
    have hpos : 0 < b-a := by omega
    have hle := Nat.le_of_dvd hpos hd
    omega
  intro a ha b hb he
  have ha' := Finset.mem_range.mp (show a ∈ Finset.range (modulus Q) from ha)
  have hb' := Finset.mem_range.mp (show b ∈ Finset.range (modulus Q) from hb)
  rcases le_total a b with hab | hba
  · exact forward a b hab hb' he
  · exact (forward b a hba ha' he.symm).symm

/-- First-principles finite CRT: the image of one full period is the
entire product space, including the empty prime set (modulus one). -/
theorem image_residues (Q : Finset ℕ) (hp : ∀ q ∈ Q, q.Prime) :
    (Finset.range (modulus Q)).image (residues Q) = assignments Q := by
  classical
  have hsub : (Finset.range (modulus Q)).image (residues Q) ⊆ assignments Q := by
    intro x hx
    obtain ⟨n,_,rfl⟩ := Finset.mem_image.mp hx
    exact residues_mem Q hp n
  have hcard : ((Finset.range (modulus Q)).image (residues Q)).card = modulus Q := by
    rw [show ((Finset.range (modulus Q)).image (residues Q)).card =
        (Finset.range (modulus Q)).card by
          first
          | exact Finset.card_image_of_injOn (residues_injOn Q hp)
          | exact Finset.card_image_iff.mpr (residues_injOn Q hp)]
    simp
  apply Finset.eq_of_subset_of_card_le hsub
  rw [card_assignments_eq_modulus, hcard]

/-- Exactly one representative realizes every finite residue vector. -/
theorem residue_representative (Q : Finset ℕ) (hp : ∀ q ∈ Q, q.Prime)
    (x : Q → ℕ) (hx : x ∈ assignments Q) :
    ∃! n : ℕ, n < modulus Q ∧ residues Q n = x := by
  classical
  rw [← image_residues Q hp] at hx
  obtain ⟨n,hn,he⟩ := Finset.mem_image.mp hx
  refine ⟨n,⟨Finset.mem_range.mp hn,he⟩,?_⟩
  rintro m ⟨hm,hmx⟩
  exact residues_injOn Q hp
    (show m ∈ (↑(Finset.range (modulus Q)) : Set ℕ) from Finset.mem_range.mpr hm)
    (show n ∈ (↑(Finset.range (modulus Q)) : Set ℕ) from hn)
    (hmx.trans he.symm)

/-- Periodicity is pointwise, not a limiting or distributional statement. -/
theorem residues_add_modulus (Q : Finset ℕ) (hp : ∀ q ∈ Q, q.Prime) (n : ℕ) :
    residues Q (n + modulus Q) = residues Q n := by
  funext q
  have hd : q.val ∣ modulus Q := by
    unfold modulus
    exact (prime_prod_dvd_iff Q (∏ p ∈ Q, p) hp).mp (dvd_refl _) q.val q.property
  change (n + modulus Q) % q.val = n % q.val
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, add_zero, Nat.mod_mod]

/-- Integer representatives of any event in the finite product space. -/
noncomputable def residueEvent (Q : Finset ℕ) (E : Finset (Q → ℕ)) :
    Finset ℕ := by
  classical
  exact (Finset.range (modulus Q)).filter (fun n => residues Q n ∈ E)

/-- Exact count transport for EVERY event, not merely independent
one- or two-coordinate tests. -/
theorem residueEvent_card (Q : Finset ℕ) (hp : ∀ q ∈ Q, q.Prime)
    (E : Finset (Q → ℕ)) (hE : E ⊆ assignments Q) :
    (residueEvent Q E).card = E.card := by
  classical
  have himage : (residueEvent Q E).image (residues Q) = E := by
    ext x
    constructor
    · intro hx
      obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hn).2
    · intro hx
      obtain ⟨n,hn,_⟩ := residue_representative Q hp x (hE hx)
      exact Finset.mem_image.mpr ⟨n,Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hn.1,hn.2.symm ▸ hx⟩,hn.2⟩
  have hi : Set.InjOn (residues Q) (↑(residueEvent Q E) : Set ℕ) := by
    intro a ha b hb he
    apply residues_injOn Q hp
      (show a ∈ (↑(Finset.range (modulus Q)) : Set ℕ) from (Finset.mem_filter.mp ha).1)
      (show b ∈ (↑(Finset.range (modulus Q)) : Set ℕ) from (Finset.mem_filter.mp hb).1)
      he
  have hc : ((residueEvent Q E).image (residues Q)).card =
      (residueEvent Q E).card := by
    first
    | exact Finset.card_image_of_injOn hi
    | exact Finset.card_image_iff.mpr hi
  rw [himage] at hc
  exact hc.symm

/-- Coordinate tests never admit a residue outside the modulus. -/
theorem allowed_subset_range (q d e : ℕ) (a b : Bool) :
    allowed q d e a b ⊆ Finset.range q := by
  intro x hx
  cases a <;> cases b
  · simpa [allowed] using hx
  · exact (Finset.mem_erase.mp (show x ∈ oneAllowed q e from hx)).2
  · exact (Finset.mem_erase.mp (show x ∈ oneAllowed q d from hx)).2
  · exact (Finset.mem_erase.mp (Finset.mem_erase.mp
      (show x ∈ twoAllowed q d e from hx)).2).2

theorem joint_subset_assignments (Q : Finset ℕ) (d e : ℕ)
    (A B : ℕ → Bool) :
    jointAssignments Q d e A B ⊆ assignments Q := by
  intro x hx
  apply Fintype.mem_piFinset.mpr
  intro q
  exact allowed_subset_range q.val d e (A q.val) (B q.val)
    (Fintype.mem_piFinset.mp hx q)

/-- The unequal-cutoff product-space correlation bound now applies
to the exact count of INTEGERS in one squarefree period. -/
theorem integer_joint_correlation_bound (Q : Finset ℕ)
    (hp : ∀ q ∈ Q, q.Prime) (d e : ℕ) (hde : d ≤ e)
    (A B : ℕ → Bool) :
    ((residueEvent Q (jointAssignments Q d e A B)).card : ℝ) /
      (modulus Q : ℝ) ≤
        (∏ q ∈ Q, single q (A q)) *
        (∏ q ∈ Q, single q (B q)) *
        (∏ q ∈ Q.filter (fun q => q ∣ e-d), (1+1/((q:ℝ)-1))) := by
  rw [residueEvent_card Q hp _ (joint_subset_assignments Q d e A B),
      ← card_assignments_eq_modulus Q]
  exact normalized_joint_le Q (fun q hq => (hp q hq).two_le) d e hde A B

/-- The existing weighted off-diagonal theorem, transported to
actual integer representatives. No independence assumption is added. -/
theorem integer_offDiagonal_bound (Q : Finset ℕ) (Y k h : ℕ)
    (hY : 0 < Y) (hQ : ∀ q ∈ Q, Y < q ∧ q ≤ Y+k)
    (hp : ∀ q ∈ Q, q.Prime)
    (b : ℕ → ℝ) (A : ℕ → ℕ → Bool)
    (hb : ∀ i, 0 ≤ b i)
    (hw : Antitone (Erdos460.ConsolidatedSieve.meanWeight Q b A)) :
    (∑ i ∈ Finset.range h, ∑ t ∈ Finset.range (h-1-i),
      (b i * b (i+t+1)) *
        (((residueEvent Q (jointAssignments Q i (i+t+1)
          (A i) (A (i+t+1)))).card : ℝ) / (modulus Q : ℝ))) ≤
      Real.exp (1/(Y:ℝ)) *
        allPairs (Erdos460.ConsolidatedSieve.meanWeight Q b A) h := by
  rw [← card_assignments_eq_modulus Q]
  calc
    _ = ∑ i ∈ Finset.range h, ∑ t ∈ Finset.range (h-1-i),
      (b i * b (i+t+1)) *
        (((jointAssignments Q i (i+t+1) (A i) (A (i+t+1))).card : ℝ) /
          ((assignments Q).card : ℝ)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro t _
      rw [residueEvent_card Q hp _ (joint_subset_assignments Q i (i+t+1)
        (A i) (A (i+t+1)))]
    _ ≤ _ := Erdos460.ConsolidatedSieve.normalized_offDiagonal_bound
      Q Y k h hY hQ hp b A hb hw

/-- A periodic sum over k complete blocks has no discrepancy.
This is independent of the CRT construction. -/
theorem periodic_sum_blocks (M : ℕ) (f : ℕ → ℝ)
    (hf : ∀ n, f (n+M) = f n) (k : ℕ) :
    (∑ n ∈ Finset.range (k*M), f n) =
      (k:ℝ) * ∑ n ∈ Finset.range M, f n := by
  have hshift (j t : ℕ) : f (j*M+t) = f t := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_mul, show j*M+M+t = (j*M+t)+M by omega, hf, ih]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    have he : (∑ n ∈ Finset.range M, f (k*M+n)) =
        ∑ n ∈ Finset.range M, f n :=
      Finset.sum_congr rfl (fun n _ => hshift k n)
    rw [he, Nat.cast_succ]
    ring

/-- Exact finite frequency: every product-space event occurs E.card
times in each full integer period, hence k*E.card times in k periods. -/
theorem integer_event_sum_blocks (Q : Finset ℕ)
    (hp : ∀ q ∈ Q, q.Prime) (E : Finset (Q → ℕ))
    (hE : E ⊆ assignments Q) (k : ℕ) :
    (∑ n ∈ Finset.range (k*modulus Q),
      if residues Q n ∈ E then (1:ℝ) else 0) = (k:ℝ)*(E.card:ℝ) := by
  classical
  let f : ℕ → ℝ := fun n => if residues Q n ∈ E then 1 else 0
  have hf (n : ℕ) : f (n+modulus Q) = f n := by
    simp only [f, residues_add_modulus Q hp n]
  change (∑ n ∈ Finset.range (k*modulus Q), f n) = _
  rw [periodic_sum_blocks (modulus Q) f hf k]
  have he : (∑ n ∈ Finset.range (modulus Q), f n) = (E.card:ℝ) := by
    unfold f
    rw [← Finset.sum_filter]
    change (∑ _n ∈ residueEvent Q E, (1:ℝ)) = _
    simp [residueEvent_card Q hp E hE]
  rw [he]

/-- Finite discrepancy bound for arbitrary N, not only complete
periods. The leftover partial period costs at most one modulus.
This is a deterministic bridge to natural density. -/
theorem integer_event_discrepancy (Q : Finset ℕ)
    (hp : ∀ q ∈ Q, q.Prime) (E : Finset (Q → ℕ))
    (hE : E ⊆ assignments Q) (N : ℕ) :
    |(∑ n ∈ Finset.range N, if residues Q n ∈ E then (1:ℝ) else 0) -
        (N:ℝ)*(E.card:ℝ)/(modulus Q:ℝ)| ≤ (modulus Q:ℝ) := by
  classical
  let M := modulus Q
  let k := N / M
  let r := N % M
  let f : ℕ → ℝ := fun n => if residues Q n ∈ E then 1 else 0
  have hM : 0 < M := modulus_pos Q hp
  have hMr : (0:ℝ) < M := by exact_mod_cast hM
  have hsplit : N = k*M+r := by
    dsimp [k,r]
    simpa [Nat.mul_comm,Nat.add_comm] using (Nat.mod_add_div N M).symm
  have hr : r < M := Nat.mod_lt _ hM
  have hrr : (r:ℝ) ≤ M := by exact_mod_cast hr.le
  have hf0 (n : ℕ) : 0 ≤ f n := by dsimp [f]; split <;> norm_num
  have hf1 (n : ℕ) : f n ≤ 1 := by dsimp [f]; split <;> norm_num
  have hblock : (∑ n ∈ Finset.range (k*M), f n) =
      (k:ℝ)*(E.card:ℝ) := integer_event_sum_blocks Q hp E hE k
  have he : (∑ n ∈ Finset.range N, f n) =
      (k:ℝ)*(E.card:ℝ) + ∑ n ∈ Finset.range r, f (k*M+n) := by
    rw [hsplit, Finset.sum_range_add, hblock]
  have hrem0 : 0 ≤ ∑ n ∈ Finset.range r, f (k*M+n) :=
    Finset.sum_nonneg (fun n _ => hf0 _)
  have hrem1 : (∑ n ∈ Finset.range r, f (k*M+n)) ≤ (r:ℝ) := by
    calc
      _ ≤ ∑ _n ∈ Finset.range r, (1:ℝ) :=
        Finset.sum_le_sum (fun n _ => hf1 _)
      _ = _ := by simp
  have hc : E.card ≤ M := by
    have h := Finset.card_le_card hE
    rw [card_assignments_eq_modulus] at h
    exact h
  have hcr : (E.card:ℝ) ≤ M := by exact_mod_cast hc
  have hfrac0 : 0 ≤ (E.card:ℝ)/(M:ℝ) := div_nonneg (by positivity) hMr.le
  have hfrac1 : (E.card:ℝ)/(M:ℝ) ≤ 1 := (div_le_iff₀ hMr).2 (by rw [one_mul]; exact hcr)
  have hsmall0 : 0 ≤ (r:ℝ)*(E.card:ℝ)/(M:ℝ) := by
    rw [mul_div_assoc]
    exact mul_nonneg (by positivity) hfrac0
  have hsmall1 : (r:ℝ)*(E.card:ℝ)/(M:ℝ) ≤ (r:ℝ) := by
    rw [mul_div_assoc]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hfrac1 (Nat.cast_nonneg r)
  have hN : (N:ℝ) = (k:ℝ)*(M:ℝ)+(r:ℝ) := by exact_mod_cast hsplit
  have hcalc : (N:ℝ)*(E.card:ℝ)/(M:ℝ) =
      (k:ℝ)*(E.card:ℝ)+(r:ℝ)*(E.card:ℝ)/(M:ℝ) := by
    rw [hN, add_mul, add_div, mul_right_comm (k:ℝ) (M:ℝ) (E.card:ℝ),
      mul_div_cancel_right₀ _ hMr.ne']
  change |(∑ n ∈ Finset.range N, f n) -
      (N:ℝ)*(E.card:ℝ)/(M:ℝ)| ≤ (M:ℝ)
  rw [he,hcalc]
  apply abs_le.mpr
  constructor <;> linarith

end Erdos460.CRTTransport

#print axioms Erdos460.CRTTransport.modulus_pos
#print axioms Erdos460.CRTTransport.card_assignments_eq_modulus
#print axioms Erdos460.CRTTransport.residues_mem
#print axioms Erdos460.CRTTransport.residues_injOn
#print axioms Erdos460.CRTTransport.image_residues
#print axioms Erdos460.CRTTransport.residue_representative
#print axioms Erdos460.CRTTransport.residues_add_modulus
#print axioms Erdos460.CRTTransport.residueEvent_card
#print axioms Erdos460.CRTTransport.allowed_subset_range
#print axioms Erdos460.CRTTransport.joint_subset_assignments
#print axioms Erdos460.CRTTransport.integer_joint_correlation_bound

#print axioms Erdos460.CRTTransport.integer_offDiagonal_bound
#print axioms Erdos460.CRTTransport.periodic_sum_blocks
#print axioms Erdos460.CRTTransport.integer_event_sum_blocks

#print axioms Erdos460.CRTTransport.integer_event_discrepancy
