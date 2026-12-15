import Lean

set_option autoImplicit false
set_option warningAsError true

namespace Erdos460.OwnerExcessDual

def positivePart (z : Int) : Int := max 0 z

/-- The incremental price for adding a prime of reciprocal mass w to a forced owner. -/
def marginal (forced tariff w : Int) : Int :=
  positivePart (forced + w - tariff) - positivePart (forced - tariff)

def total (ws : List Int) : Int := ws.foldr (· + ·) 0

theorem marginal_nonneg (forced tariff w : Int) (hw : 0 ≤ w) :
    0 ≤ marginal forced tariff w := by
  unfold marginal positivePart
  omega

theorem marginal_superadditive (forced tariff u v : Int)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    marginal forced tariff u + marginal forced tariff v ≤
      marginal forced tariff (u + v) := by
  unfold marginal positivePart
  omega

/-- Pricing each distinct additional prime at the forced baseline is a lower bound
on the owner's full additional overload, even if multiple primes share the owner. -/
theorem sum_marginal_le_owner (forced tariff : Int) (ws : List Int)
    (hn : ∀ w ∈ ws, 0 ≤ w) :
    total (ws.map (marginal forced tariff)) ≤ marginal forced tariff (total ws) := by
  induction ws with
  | nil => simp [total, marginal]
  | cons w ws ih =>
    have hw := hn w (by simp)
    have hws : ∀ v ∈ ws, 0 ≤ v := fun v hv => hn v (by simp [hv])
    have hpos : ∀ zs : List Int, (∀ z ∈ zs, 0 ≤ z) → 0 ≤ total zs := by
      intro zs
      induction zs with
      | nil => simp [total]
      | cons x xs hx =>
        intro ha
        have hx' := ha x (by simp)
        have hxs : ∀ z ∈ xs, 0 ≤ z := fun z hz => ha z (by simp [hz])
        have hh := hx hxs
        simp only [total, List.foldr_cons] at hh ⊢
        omega
    have h₁ := ih hws
    have h₂ := marginal_superadditive forced tariff w (total ws) hw (hpos ws hws)
    simp only [total, List.map_cons, List.foldr_cons] at h₁ h₂ ⊢
    omega

structure Owner where
  forced : Int
  tariff : Int
  extra : List Int

def fullOverload (o : Owner) : Int :=
  positivePart (o.forced + total o.extra - o.tariff)

def forcedOverload (o : Owner) : Int :=
  positivePart (o.forced - o.tariff)

def baselinePrices (o : Owner) : List Int :=
  o.extra.map (marginal o.forced o.tariff)

/-- Global assembly. When a valid row-price certificate supplies the left inequality,
add its value to the forced-prime lower bound. -/
theorem dual_assembly (os : List Owner) (credit : Int)
    (hn : ∀ o ∈ os, ∀ w ∈ o.extra, 0 ≤ w)
    (hcredit : credit ≤ total (os.map fun o => total (baselinePrices o))) :
    total (os.map forcedOverload) + credit ≤ total (os.map fullOverload) := by
  have hsum : total (os.map forcedOverload) +
      total (os.map fun o => total (baselinePrices o)) ≤ total (os.map fullOverload) := by
    clear hcredit credit
    induction os with
    | nil => simp [total]
    | cons o os ih =>
      have ho : ∀ w ∈ o.extra, 0 ≤ w := hn o (by simp)
      have htail : ∀ a ∈ os, ∀ w ∈ a.extra, 0 ≤ w := fun a ha => hn a (by simp [ha])
      have ht := ih htail
      have hp := sum_marginal_le_owner o.forced o.tariff o.extra ho
      simp only [baselinePrices, fullOverload, forcedOverload, marginal, List.map_cons,
        total, List.foldr_cons] at ht hp ⊢
      omega
  omega

/-- A used prime pays every residual row assigned to it, once the sum of
all such prices is below its budget. Rows must be partitioned, not copied. -/
structure PrimeBucket where
    budget : Int
    rows : List Int

theorem partition_price_le_budget (bs : List PrimeBucket)
    (hcap : ∀ b ∈ bs, total b.rows ≤ b.budget) :
    total (bs.flatMap PrimeBucket.rows) ≤ total (bs.map PrimeBucket.budget) := by
  have append_total (u v : List Int) : total (u ++ v) = total u + total v := by
    induction u with
    | nil => simp [total]
    | cons x xs ih =>
      simp only [List.cons_append, total, List.foldr_cons] at ih ⊢
      omega
  induction bs with
  | nil => simp [total]
  | cons b bs ih =>
    have h := hcap b (by simp)
    have htail := ih (fun a ha => hcap a (by simp [ha]))
    rw [List.flatMap_cons, append_total]
    simp only [List.map_cons, total, List.foldr_cons] at h htail ⊢
    omega

theorem row_dual_certificate (os : List Owner) (bs : List PrimeBucket)
    (hn : ∀ o ∈ os, ∀ w ∈ o.extra, 0 ≤ w)
    (hcap : ∀ b ∈ bs, total b.rows ≤ b.budget)
    (hbudget : bs.map PrimeBucket.budget = os.flatMap baselinePrices) :
    total (os.map forcedOverload) + total (bs.flatMap PrimeBucket.rows) ≤
      total (os.map fullOverload) := by
  have haux : ∀ as : List Owner, total (as.flatMap baselinePrices) =
    total (as.map fun o => total (baselinePrices o)) := by
    have ha (u v : List Int) : total (u ++ v) = total u + total v := by
      induction u with
      | nil => simp [total]
      | cons x xs ih =>
        simp only [List.cons_append, total, List.foldr_cons] at ih ⊢
        omega
    intro as
    induction as with
    | nil => rfl
    | cons o as ih =>
      rw [List.flatMap_cons, ha, ih]
      rfl
  apply dual_assembly os _ hn
  rw [← haux, ← hbudget]
  exact partition_price_le_budget bs hcap

/-- Rational slope (slope / scale) gives a linear support bound. Unlike
baseline marginals it can detect two individually free charges whose sum
overloads one owner. The remaining term is the signed fixed baseline. -/
theorem slope_support (scale slope forced tariff extra : Int)
    (hl : 0 ≤ slope) (hu : slope ≤ scale) :
    slope * (forced - tariff) + slope * extra ≤
      scale * positivePart (forced + extra - tariff) := by
  have eq : slope * (forced - tariff) + slope * extra =
      slope * (forced + extra - tariff) := by grind
  rw [eq]
  unfold positivePart
  by_cases h : 0 ≤ forced + extra - tariff
  · have hm : max 0 (forced + extra - tariff) = forced + extra - tariff := by omega
    rw [hm]
    exact Int.mul_le_mul_of_nonneg_right hu h
  · have hn : forced + extra - tariff ≤ 0 := by omega
    have hm : max 0 (forced + extra - tariff) = 0 := by omega
    rw [hm, Int.mul_zero]
    exact Int.mul_nonpos_of_nonneg_of_nonpos hl hn

#print axioms slope_support
#print axioms partition_price_le_budget
#print axioms row_dual_certificate

#print axioms marginal_nonneg
#print axioms marginal_superadditive
#print axioms sum_marginal_le_owner
#print axioms dual_assembly

end Erdos460.OwnerExcessDual
