/- Core-only cover and scaled rational excess lemmas. The prime trace
   is checked separately; these theorems do not certify that trace. -/
namespace MiddleAssignment

def Covers (edges : List (List Nat)) (S : Nat → Prop) : Prop :=
  ∀ w ∈ edges, ∃ p ∈ w, S p

def excess (load cap : Nat) : Nat := load - cap

theorem singleton_forced {edges : List (List Nat)} {S : Nat → Prop}
    {p : Nat} (h : Covers edges S) (hw : [p] ∈ edges) : S p := by
  obtain ⟨q, hq, hs⟩ := h [p] hw
  have he : q = p := by simpa using hq
  exact he ▸ hs

theorem pair_forced {edges : List (List Nat)} {S : Nat → Prop}
    {p q : Nat} (h : Covers edges S) (hw : [p,q] ∈ edges) :
    S p ∨ S q := by
  obtain ⟨r, hr, hs⟩ := h [p,q] hw
  simp at hr
  rcases hr with he | he
  · exact Or.inl (he ▸ hs)
  · exact Or.inr (he ▸ hs)

theorem smaller_load_larger_cap (x y c d : Nat)
    (hxy : y ≤ x) (hcd : c ≤ d) :
    excess y d ≤ excess x c := by
  unfold excess
  omega

theorem pair_floor (base x y actual : Nat) (h : y ≤ x)
    (hc : base+x ≤ actual ∨ base+y ≤ actual) :
    base+y ≤ actual := by
  rcases hc with hx | hy <;> omega

theorem redundant_strict (base load cap : Nat) (h : cap < load) :
    base < base + excess load cap := by
  unfold excess
  omega

example : excess 1429 (2*149) = 1131 := by decide
example : excess 941 (2*659) = 0 := by decide
example : excess 773 (2*673) = 0 := by decide

#print axioms singleton_forced
#print axioms pair_forced
#print axioms smaller_load_larger_cap
#print axioms pair_floor
#print axioms redundant_strict
end MiddleAssignment
