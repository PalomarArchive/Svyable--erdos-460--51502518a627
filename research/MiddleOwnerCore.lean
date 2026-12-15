/- Core-only finite arithmetic for mandatory prime mass.
   Nat masses are scaled by a common denominator. The actual
   prime-cover construction and the asymptotic estimate are not proved here. -/
namespace Erdos460MiddleOwner

def excess (load cap : Nat) : Nat := load - cap

theorem owner_bracket (forced chosen cap : Nat) (h : forced ≤ chosen) :
    excess forced cap ≤ excess chosen cap ∧
    excess chosen cap ≤ excess forced cap + (chosen - forced) := by
  unfold excess
  omega

theorem bin_lower (a b c d : Nat) :
    excess (a+b) (c+d) ≤ excess a c + excess b d := by
  unfold excess
  omega

theorem forced_minimum (forced least chosen cap : Nat)
    (heq : forced = least) (h : forced ≤ chosen) :
    excess least cap ≤ excess chosen cap := by
  subst least
  exact (owner_bracket forced chosen cap h).1

theorem delay_lower (forced cap : Nat) (h : 2*cap ≤ forced) :
    forced ≤ 2 * excess forced cap := by
  unfold excess
  omega

example : excess 9 4 = 5 := by decide
example : ¬ (excess 9 4 ≤ excess 3 4) := by decide
example : excess 4 4 = 0 := by decide

#print axioms owner_bracket
#print axioms bin_lower
#print axioms forced_minimum
#print axioms delay_lower
end Erdos460MiddleOwner
