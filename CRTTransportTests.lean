import CRTTransport

open Erdos460.CRTTransport Erdos460.UnequalCutoff Erdos460.SieveCounts

example : modulus (∅ : Finset ℕ) = 1 := by decide
example : modulus ({2,3,5} : Finset ℕ) = 30 := by decide
example : modulus ({2,3,5,7} : Finset ℕ) = 210 := by decide
example : residues ({2,3} : Finset ℕ) 5 ⟨2,by decide⟩ = 1 := by decide
example : residues ({2,3} : Finset ℕ) 5 ⟨3,by decide⟩ = 2 := by decide
example : (allowed 2 0 1 true true).card = 0 := by decide
example : (allowed 2 0 2 true true).card = 1 := by decide
example : (allowed 2 0 1 false true).card = 1 := by decide
example : (allowed 2 0 1 false false).card = 2 := by decide
example : (allowed 5 1 2 true true).card = 3 := by decide

example (n : ℕ) : residues (∅ : Finset ℕ) (n+1) = residues ∅ n := by
  have h := residues_add_modulus (∅ : Finset ℕ)
    (by simp) n
  simpa [modulus] using h
