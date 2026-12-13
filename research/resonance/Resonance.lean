import «research».«signed-sieve».Prefix

/-! Exact resonance for products of finite nonnegative divisor mixtures.
The moduli need not be distinct or coprime. The complete finite statement
uses the least common multiple in the mean and retains the remainder defect.
This file imports only a previously audited core-Lean prefix donor. -/

set_option autoImplicit false
set_option warningAsError true

namespace Erdos460.Resonance
open Erdos460.SignedSieve

def termProduct (t u : Term) : Term :=
  ⟨Nat.lcm t.modulus u.modulus, t.coefficient * u.coefficient⟩

def productWith (t : Term) : List Term → List Term
  | [] => []
  | u :: us => termProduct t u :: productWith t us

def productTerms : List Term → List Term → List Term
  | [], _ => []
  | t :: ts, ys => productWith t ys ++ productTerms ts ys

/-- The sum of the exact joint period means; repeated moduli are retained. -/
def lcmMassRow (t : Term) : List Term → Rat
  | [] => 0
  | u :: us => t.coefficient * u.coefficient /
      (Nat.lcm t.modulus u.modulus : Rat) + lcmMassRow t us

def lcmMass : List Term → List Term → Rat
  | [], _ => 0
  | t :: ts, ys => lcmMassRow t ys + lcmMass ts ys

theorem kernel_append (xs ys : List Term) (d : Nat) :
    kernel (xs ++ ys) d = kernel xs d + kernel ys d := by
  induction xs with
  | nil => simp [kernel] <;> grind
  | cons t ts ih =>
    simp only [List.cons_append, kernel, ih]
    grind

theorem kernel_productWith (t : Term) (ys : List Term) (d : Nat) :
    kernel (productWith t ys) d =
      (if t.modulus ∣ d then t.coefficient else 0) * kernel ys d := by
  induction ys with
  | nil => simp [productWith, kernel]
  | cons u us ih =>
    by_cases ht : t.modulus ∣ d <;> by_cases hu : u.modulus ∣ d <;>
      simp [productWith, termProduct, kernel, Nat.lcm_dvd_iff, ht, hu, ih] <;> grind

/-- Exact pointwise product law with no pairwise-coprime hypothesis. -/
theorem kernel_productTerms (xs ys : List Term) (d : Nat) :
    kernel (productTerms xs ys) d = kernel xs d * kernel ys d := by
  induction xs with
  | nil => simp [productTerms, kernel]
  | cons t ts ih =>
    simp only [productTerms, kernel_append, kernel_productWith, ih, kernel]
    grind

theorem valid_productWith (t : Term) (ys : List Term)
    (ht : 0 < t.modulus ∧ 0 ≤ t.coefficient) (hy : Valid ys) :
    Valid (productWith t ys) := by
  induction ys with
  | nil =>
    intro u hu
    simp [productWith] at hu
  | cons u us ih =>
    have hu := hy u (by simp)
    have hus : Valid us := fun v hv => hy v (by simp [hv])
    intro v hv
    simp only [productWith, List.mem_cons] at hv
    rcases hv with he | hm
    · subst v
      exact ⟨Nat.lcm_pos ht.1 hu.1, Rat.mul_nonneg ht.2 hu.2⟩
    · exact ih hus v hm

theorem valid_productTerms (xs ys : List Term) (hx : Valid xs) (hy : Valid ys) :
    Valid (productTerms xs ys) := by
  induction xs with
  | nil =>
    intro u hu
    simp [productTerms] at hu
  | cons t ts ih =>
    have ht := hx t (by simp)
    have hts : Valid ts := fun u hu => hx u (by simp [hu])
    intro v hv
    simp only [productTerms, List.mem_append] at hv
    rcases hv with hm | hm
    · exact valid_productWith t ys ht hy v hm
    · exact ih hts v hm

theorem mass_append (xs ys : List Term) :
    mass (xs ++ ys) = mass xs + mass ys := by
  induction xs with
  | nil => simp [mass] <;> grind
  | cons t ts ih =>
    simp only [List.cons_append, mass, ih]
    grind

theorem mass_productWith (t : Term) (ys : List Term) :
    mass (productWith t ys) = lcmMassRow t ys := by
  induction ys with
  | nil => rfl
  | cons u us ih =>
    simp only [productWith, mass, termProduct, lcmMassRow, ih]

theorem mass_productTerms (xs ys : List Term) :
    mass (productTerms xs ys) = lcmMass xs ys := by
  induction xs with
  | nil => rfl
  | cons t ts ih =>
    simp only [productTerms, mass_append, mass_productWith, lcmMass, ih]

/-- Exact sum of a product on the first H positive gaps. The correction is
the joint mean with lcm denominators, minus a nonnegative remainder defect. -/
theorem product_prefix_exact (xs ys : List Term) (hx : Valid xs) (hy : Valid ys)
    (H : Nat) :
    sumR (fun i => kernel xs (i+1) * kernel ys (i+1)) H =
      (H : Rat) * lcmMass xs ys - defect (productTerms xs ys) H := by
  simpa only [kernel_productTerms, mass_productTerms] using
    kernel_prefix_exact (productTerms xs ys) (valid_productTerms xs ys hx hy) H

/-- Main theorem: exact resonance-corrected weighted prefix domination.
No coprimality, equal modulus, probability normalization or asymptotic
hypothesis is needed. The weight conditions refer only to the finite row. -/
theorem product_weighted_prefix_le (xs ys : List Term) (hx : Valid xs)
    (hy : Valid ys) (w : Nat → Rat) (H : Nat) (hw : 0 ≤ w H)
    (hdec : ∀ i, i < H → w (i+1) ≤ w i) :
    sumR (fun i => w i * (kernel xs (i+1) * kernel ys (i+1))) H ≤
      lcmMass xs ys * sumR w H := by
  have hp : ∀ k, k ≤ H →
      sumR (fun i => kernel xs (i+1) * kernel ys (i+1) - lcmMass xs ys) k ≤ 0 := by
    intro k _
    rw [sumR_sub, product_prefix_exact xs ys hx hy k, sumR_const]
    have hd := defect_nonneg (productTerms xs ys) (valid_productTerms xs ys hx hy) k
    grind
  have hs := weighted_prefix_nonpos
    (fun i => kernel xs (i+1) * kernel ys (i+1) - lcmMass xs ys) w H hp hw hdec
  have he : (fun i => w i * (kernel xs (i+1) * kernel ys (i+1) - lcmMass xs ys)) =
      (fun i => w i * (kernel xs (i+1) * kernel ys (i+1)) - lcmMass xs ys * w i) := by
    funext i
    grind
  rw [he, sumR_sub, sumR_scale] at hs
  grind

/-- Dropping the lcm correction is false even for two normalized kernels.
Each kernel has mean one, but their identical parity support doubles it. -/
theorem overlap_mod_two_falsifier :
    let xs : List Term := [⟨2, 2⟩]
    mass xs = 1 ∧ lcmMass xs xs = 2 ∧
      2 < sumR (fun i => kernel xs (i+1) * kernel xs (i+1)) 2 := by
  simp [mass, lcmMass, lcmMassRow, sumR, kernel] <;> decide +kernel

/-- Coprime regression and incomplete period: 2 and 3 coincide first at 6. -/
theorem coprime_fixture :
    let xs : List Term := [⟨2, 2⟩]
    let ys : List Term := [⟨3, 3⟩]
    lcmMass xs ys = 1 ∧
      sumR (fun i => kernel xs (i+1) * kernel ys (i+1)) 5 = 0 ∧
      sumR (fun i => kernel xs (i+1) * kernel ys (i+1)) 6 = 6 := by
  simp [mass, lcmMass, lcmMassRow, sumR, kernel] <;> decide +kernel

#print axioms kernel_productTerms
#print axioms valid_productTerms
#print axioms mass_productTerms
#print axioms product_prefix_exact
#print axioms product_weighted_prefix_le
#print axioms overlap_mod_two_falsifier
#print axioms coprime_fixture

end Erdos460.Resonance
