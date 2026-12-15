import Lean
set_option warningAsError true
namespace HarmonicBand

/-- Credit and weight in one tariff group. A band bounds all its tariffs by U. -/
structure Row where
  tariff : Rat
  credit : Rat
  weight : Rat

def credit (rs : List Row) : Rat := (rs.map Row.credit).sum
def weight (rs : List Row) : Rat := (rs.map Row.weight).sum

theorem weight_nonneg (rs : List Row)
    (h : ∀ r ∈ rs, 0 ≤ r.weight) : 0 ≤ weight rs := by
  induction rs with
  | nil => simp [weight]
  | cons r rs ih =>
    have hr := h r (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    simp only [weight, List.map_cons, List.sum_cons] at *
    grind

/-- No distribution or independence assumption: sum the actual local payment inequalities. -/
theorem band_cap (rs : List Row) (U : Rat)
    (h : ∀ r ∈ rs, 0 ≤ r.weight ∧ r.tariff ≤ U ∧ r.credit ≤ r.tariff * r.weight) :
    credit rs ≤ U * weight rs := by
  induction rs with
  | nil => simp [credit, weight]
  | cons r rs ih =>
    obtain ⟨hw, hk, hc⟩ := h r (by simp)
    have hr : r.credit ≤ U * r.weight :=
      Rat.le_trans hc (Rat.mul_le_mul_of_nonneg_right hk hw)
    have ht := ih (fun x hx => h x (by simp [hx]))
    simp only [credit, weight, List.map_cons, List.sum_cons] at *
    grind

/-- Dyadic compression: for a complete band of L tariff groups with upper
    tariff at most 2L, mean credit at least mu pays at least mu/2 in weight.
    L is a supplied positive scale; its relation to an actual index band
    must be checked by the caller. -/
theorem band_payment (rs : List Row) (L U mu : Rat)
    (hL : 0 < L) (hU : U ≤ 2 * L)
    (h : ∀ r ∈ rs, 0 ≤ r.weight ∧ r.tariff ≤ U ∧ r.credit ≤ r.tariff * r.weight)
    (hmean : L * mu ≤ credit rs) :
    mu ≤ 2 * weight rs := by
  have hw := weight_nonneg rs (fun r hr => (h r hr).1)
  have hb := band_cap rs U h
  have hu := Rat.mul_le_mul_of_nonneg_right hU hw
  apply Rat.le_of_mul_le_mul_left (c := L) _ hL
  grind

/-- Pay disjoint bands by their actual weight budgets; no positive fraction
    of all bands required. Disjointness and actual weights are external inputs. -/
theorem band_count_payment (ws : List Rat) (mu : Rat)
    (h : ∀ w ∈ ws, mu ≤ 2 * w) :
    (ws.length : Rat) * mu ≤ 2 * ws.sum := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    have hw := h w (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    simp only [List.length_cons, List.sum_cons]
    push_cast
    grind

/-- Boundary: a paid band can attain exactly the factor two in the abstract
    interface. This is not a full dyadic band's exact extremizer. -/
theorem boundary_payment :
    credit [⟨2, 1, 1/2⟩] = 1 ∧ 2 * weight [⟨2, 1, 1/2⟩] = 1 := by
  simp [credit, weight] <;> grind

#print axioms weight_nonneg
#print axioms band_cap
#print axioms band_payment
#print axioms band_count_payment
#print axioms boundary_payment
end HarmonicBand
