import Init
import Lean.Elab.Tactic.Omega

/-! Finite certificates for the strict primorial middle. Nat weights model
rational weights after common scaling; no analytic or asymptotic hypothesis. -/
namespace Erdos460.MiddleBandExcess

def Admits (legal billed : Nat → Nat → Prop) (chosen : Nat → Prop)
    (ds : List Nat) : Prop :=
  ∀ d ∈ ds, ∃ p, legal d p ∧ (billed d p → chosen p)

def IsForced (legal billed : Nat → Nat → Prop) (ds : List Nat)
    (p : Nat) : Prop :=
  ∃ d ∈ ds, legal d p ∧ billed d p ∧ (∀ q, legal d q → q = p)

/-- If a rejection has an unbilled witness, it imposes no condition on the
paid prime set. Every other rejection imposes a hitting-set constraint. -/
theorem admits_iff_hits_paid_rows (legal billed : Nat → Nat → Prop)
    (chosen : Nat → Prop) (ds : List Nat) :
    Admits legal billed chosen ds ↔
      ∀ d ∈ ds, (¬ ∃ p, legal d p ∧ ¬ billed d p) →
        ∃ p, legal d p ∧ billed d p ∧ chosen p := by
  classical
  constructor
  · intro h d hd hfree
    obtain ⟨p, hl, hp⟩ := h d hd
    have hb : billed d p := by
      exact Classical.byContradiction fun hnot =>
        hfree ⟨p, hl, hnot⟩
    exact ⟨p, hl, hb, hp hb⟩
  · intro h d hd
    by_cases hf : ∃ p, legal d p ∧ ¬ billed d p
    · obtain ⟨p, hl, hn⟩ := hf
      exact ⟨p, hl, fun hb => (hn hb).elim⟩
    · obtain ⟨p, hl, _, hc⟩ := h d hd hf
      exact ⟨p, hl, fun _ => hc⟩

theorem forced_mem (legal billed : Nat → Nat → Prop) (chosen : Nat → Prop)
    (ds : List Nat) (h : Admits legal billed chosen ds)
    {p : Nat} (hp : IsForced legal billed ds p) : chosen p := by
  obtain ⟨d, hd, _, hb, hu⟩ := hp
  obtain ⟨q, hq, hc⟩ := h d hd
  have he := hu q hq
  subst q
  exact hc hb

def load (weight owner : Nat → Nat) (picked : Nat → Bool) (a : Nat) :
    List Nat → Nat
  | [] => 0
  | p :: ps => (if picked p = true ∧ owner p = a then weight p else 0) +
      load weight owner picked a ps

def excess (h cap : Nat → Nat) : List Nat → Nat
  | [] => 0
  | a :: as => (h a - cap a) + excess h cap as

theorem load_mono (weight owner : Nat → Nat) (p q : Nat → Bool) (a : Nat)
    (ps : List Nat) (h : ∀ n, p n = true → q n = true) :
    load weight owner p a ps ≤ load weight owner q a ps := by
  induction ps with
  | nil => exact Nat.le_refl 0
  | cons n ns ih =>
    by_cases hp : p n = true ∧ owner n = a
    · have hq := And.intro (h n hp.1) hp.2
      simp [load, hp, hq, Nat.add_le_add_left ih]
    · simp only [load, ite_eq_right_iff.mpr (fun h => (hp h).elim), Nat.zero_add]
      exact Nat.le_trans ih (Nat.le_add_left _ _)

theorem excess_mono (g h cap : Nat → Nat) (as : List Nat)
    (hle : ∀ a, g a ≤ h a) : excess g cap as ≤ excess h cap as := by
  induction as with
  | nil => exact Nat.le_refl 0
  | cons a as ih =>
    simp only [excess]
    have ha := hle a
    omega

/-- Single legal billed witnesses give a certified lower bound for every
assignment, regardless of tie breaking on the remaining rows. -/
theorem forced_excess_le (legal billed : Nat → Nat → Prop) (ds ps as : List Nat)
    (weight owner cap : Nat → Nat) (forced chosen : Nat → Bool)
    (hf : ∀ p, forced p = true → IsForced legal billed ds p)
    (hc : Admits legal billed (fun p => chosen p = true) ds) :
    excess (fun a => load weight owner forced a ps) cap as ≤
      excess (fun a => load weight owner chosen a ps) cap as := by
  apply excess_mono
  intro a
  exact load_mono weight owner forced chosen a ps
    (fun p hp => forced_mem legal billed _ ds hc (hf p hp))

/-- If the forced set itself admits a cover, the optimization is solved
exactly: it achieves the minimum excess among all witness assignments.
The coverage premise is separate from the finite census. -/
theorem forced_attains_optimum (legal billed : Nat → Nat → Prop) (ds ps as : List Nat)
    (weight owner cap : Nat → Nat) (forced : Nat → Bool)
    (hf : ∀ p, forced p = true → IsForced legal billed ds p)
    (hcover : Admits legal billed (fun p => forced p = true) ds) :
    ∃ best : Nat → Bool,
      Admits legal billed (fun p => best p = true) ds ∧
      best = forced ∧
      ∀ chosen : Nat → Bool, Admits legal billed (fun p => chosen p = true) ds →
        excess (fun a => load weight owner best a ps) cap as ≤
          excess (fun a => load weight owner chosen a ps) cap as := by
  exact ⟨forced, hcover, rfl, fun chosen hc =>
    forced_excess_le legal billed ds ps as weight owner cap forced chosen hf hc⟩

/-- One additive delay tail and one prompt multiplicity tail suffice. Their
cost may overlap; no assignment-independent disjointness is asserted. -/
theorem excess_delay_split (prompt late cap : Nat → Nat) (as : List Nat) :
    excess (fun a => prompt a + late a) cap as ≤
      (as.map late).sum + excess prompt cap as := by
  induction as with
  | nil => exact Nat.le_refl 0
  | cons a as ih =>
    simp only [excess, List.map_cons, List.sum_cons]
    omega

def greedyBefore (n d : Nat) : List Nat :=
  (List.range d).foldl
    (fun bs a => if (bs.all fun b => Nat.gcd (n-a) (n-b) == 1) then a :: bs else bs) []

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
/-- The Y=13 row d=107 forces p=23 at owner a=61; all other earlier
owners (including zero) contribute gcd 1. Kernel replay, not native code. -/
theorem single_prime_greedy_control :
    (greedyBefore 30030 107).filter
      (fun a => Nat.gcd (30030-107) (30030-a) != 1) = [61] ∧
    Nat.gcd (30030-107) (30030-61) = 23 := by decide

theorem finite_single_prime_control :
    (1000000000000 : Nat) / 23 >
      (1601546 * 1000000 + 61 - 1) / 61 := by decide

end Erdos460.MiddleBandExcess

#print axioms Erdos460.MiddleBandExcess.admits_iff_hits_paid_rows
#print axioms Erdos460.MiddleBandExcess.forced_mem
#print axioms Erdos460.MiddleBandExcess.forced_excess_le
#print axioms Erdos460.MiddleBandExcess.excess_delay_split
#print axioms Erdos460.MiddleBandExcess.finite_single_prime_control

#print axioms Erdos460.MiddleBandExcess.single_prime_greedy_control

#print axioms Erdos460.MiddleBandExcess.forced_attains_optimum
