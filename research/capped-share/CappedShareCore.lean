/- Erdős 460 primorial capped-share lemma (Sven, Dec 11): weaker than excess
   vanishing. If some legal witness assignment has
     sum_a min(H_a, sqrt(log Y)/a) >= c log Y,
   then M(Y) >= c sqrt(log Y), since each capped term is <= sqrt(log Y)/a.
   Only a fixed positive share of prime weight must fit under owner caps;
   excess need not vanish (it provably does not: E(T) >= c log Y).
   This file certifies the finite algebra only. The analytic share bound
   is OPEN. Core-only Lean 4.36.0, no imports. -/

namespace CappedShare

/-- Capped charge of one owner: mass H, cap t = T / a. -/
def capped (H t : Rat) : Rat := min H t

/-- Excess of one owner above its cap. -/
def excess (H t : Rat) : Rat := max (H - t) 0

theorem capped_le_cap (H t : Rat) : capped H t ≤ t := by
  unfold capped; grind

theorem capped_le_mass (H t : Rat) : capped H t ≤ H := by
  unfold capped; grind

/-- Capped = total − excess, pointwise. Share and excess can both be
    Theta(log Y); neither must vanish. -/
theorem capped_eq_sub_excess (H t : Rat) :
    capped H t = H - excess H t := by
  unfold capped excess; grind

/-- Monotonicity in mass: a sub-assignment (e.g. singleton bin, at most
    one prime per owner) lower-bounds the full capped sum. -/
theorem capped_mono {H H' t : Rat} (h : H' ≤ H) :
    capped H' t ≤ capped H t := by
  unfold capped; grind

def sumRat : List Rat → Rat
  | [] => 0
  | x :: xs => x + sumRat xs

/-- Summed cap bound: total capped <= sum of caps = T * M(Y) at t_a = T/a. -/
theorem sum_capped_le_sum_cap :
    ∀ owners : List (Rat × Rat),
      sumRat (owners.map fun o => capped o.1 o.2) ≤
        sumRat (owners.map fun o => o.2)
  | [] => by simp [sumRat]
  | o :: os => by
      simp only [List.map_cons, sumRat]
      have h1 := capped_le_cap o.1 o.2
      have h2 := sum_capped_le_sum_cap os
      grind

/-- Summed monotonicity over triples (H, H', t) with H' <= H pointwise:
    singleton-bin capped mass <= full capped mass. -/
theorem sum_capped_mono :
    ∀ owners : List (Rat × Rat × Rat),
      (∀ o ∈ owners, o.2.1 ≤ o.1) →
      sumRat (owners.map fun o => capped o.2.1 o.2.2) ≤
        sumRat (owners.map fun o => capped o.1 o.2.2)
  | [], _ => by simp [sumRat]
  | o :: os, h => by
      simp only [List.map_cons, sumRat]
      have h1 : capped o.2.1 o.2.2 ≤ capped o.1 o.2.2 :=
        capped_mono (h o (by simp))
      have h2 := sum_capped_mono os (fun x hx => h x (List.mem_cons_of_mem o hx))
      grind

/-- Transfer, abstract form: capped share >= cL and caps summing to T*M
    force cL <= T * M. With T = sqrt(log Y), L = log Y: M >= c sqrt(log Y)
    once T > 0 (division step is analytic bookkeeping, not certified here). -/
theorem share_forces_weight {cL TM : Rat} {owners : List (Rat × Rat)}
    (hshare : cL ≤ sumRat (owners.map fun o => capped o.1 o.2))
    (hcaps : sumRat (owners.map fun o => o.2) = TM) :
    cL ≤ TM := by
  have := sum_capped_le_sum_cap owners
  grind

/-- Control (Y=13 singleton): owner a=29, prime p=19, T=1:
    capped = 1/29 exactly; excess 10/551 is discarded, share survives. -/
theorem control_singleton_y13 :
    capped (1 / 19) (1 / 29) = 1 / 29 ∧ excess (1 / 19) (1 / 29) = 10 / 551 := by
  unfold capped excess; constructor <;> grind

/-- Falsifier control: capped share can be tiny vs total mass for one owner;
    the lemma needs the share summed over owners, not per-owner. -/
theorem control_share_not_per_owner :
    capped 100 1 = 1 ∧ excess 100 1 = 99 := by
  unfold capped excess; constructor <;> grind

/-- Boundary control: mass exactly at cap, zero excess, full share. -/
theorem control_at_cap (t : Rat) : capped t t = t ∧ excess t t = 0 := by
  unfold capped excess; constructor <;> grind

#print axioms capped_eq_sub_excess
#print axioms sum_capped_le_sum_cap
#print axioms sum_capped_mono
#print axioms share_forces_weight
#print axioms control_singleton_y13

end CappedShare
