/- Scaled natural-number core; no claim to formalize the prime scan. -/
namespace MiddleMandatoryDelay

def excess (x c : Nat) : Nat := x-c

theorem delay_monotone (x c d : Nat) (h : d ≤ c) :
    excess x c ≤ excess x d := by
  unfold excess
  omega

theorem group_superadditive (x y c : Nat) :
    excess x c + excess y c ≤ excess (x+y) c := by
  unfold excess
  omega

def mass : List Nat → Nat
  | [] => 0
  | x :: xs => x + mass xs

def individual (c : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => excess x c + individual c xs

theorem individual_le_group (c : Nat) : ∀ xs : List Nat,
    individual c xs ≤ excess (mass xs) c
  | [] => by simp [individual, mass, excess]
  | x :: xs => by
    simp only [individual, mass]
    have h := individual_le_group c xs
    have h2 := group_superadditive x (mass xs) c
    omega

theorem three_way (a i e : Nat) (hai : a ≤ i) (hie : i ≤ e) :
    a + (i-a) + (e-i) = e := by omega

theorem delayed_private_control :
    Nat.gcd (9699690-61) (9699690-107) = 23 ∧
    Nat.gcd (9699690-1) (9699690-107) = 53 ∧
    Nat.gcd (9699690-61) (9699690-199) = 23 ∧
    Nat.gcd (9699690-1) (9699690-199) = 1 := by decide

#print axioms delay_monotone
#print axioms group_superadditive
#print axioms individual_le_group
#print axioms three_way
#print axioms delayed_private_control
end MiddleMandatoryDelay
