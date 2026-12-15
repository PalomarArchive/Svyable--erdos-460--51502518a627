import ActivatedMoments

open Erdos460.SieveCounts Erdos460.UnequalCutoff

-- Four activation combinations, including the modulus-two boundary.
example : (allowed 2 0 1 false false).card = 2 := by decide
example : (allowed 2 0 1 true false).card = 1 := by decide
example : (allowed 2 0 1 false true).card = 1 := by decide
example : (allowed 2 0 1 true true).card = 0 := by decide

-- Coincident forbidden residues must not be subtracted twice.
example : (allowed 2 0 2 true true).card = 1 := by decide
example : (allowed 5 1 6 true true).card = 4 := by decide
example : (allowed 5 1 2 true true).card = 3 := by decide

-- The diagonal is p, not p². For q=2 and one active test p=1/2.
example : joint 2 0 0 true true = (1/2 : ℝ) := by norm_num [joint]
example : single 2 true * single 2 true = (1/4 : ℝ) := by
  norm_num [single]

-- Empty active tests have full probability, even for different offsets.
example : joint 2 0 1 false false = 1 := by norm_num [joint]
example : (assignments (∅ : Finset ℕ)).card = 1 := by
  rw [card_assignments]
  simp

-- Independent oracle on the small local residue counts: every q in [2, 8],
-- every d,e in [0, 8], and all activation flag combinations.
def localOracle (q d e : ℕ) (a b : Bool) : Nat :=
  ((List.range q).filter fun x =>
    (!a || x != d % q) && (!b || x != e % q)).length

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
example :
    ((List.range 9).drop 2).all (fun q =>
      (List.range 9).all (fun d =>
        (List.range 9).all (fun e =>
          [false, true].all (fun a =>
            [false, true].all (fun b =>
              decide ((allowed q d e a b).card = localOracle q d e a b)))))) = true := by
  decide

open Erdos460.ActivatedMoments

-- Exercise the actual bridge at the empty product and diagonal.
example (Q : Finset ℕ) (A : ℕ → Bool) :
    jointAssignments Q 0 0 A A = event Q 0 A :=
  diagonal_count Q 0 A

example (w : ℕ → ℝ) (A : ℕ → ℕ → Bool) :
    survivorWeight (∅ : Finset ℕ) ∅ w A (fun _ => 0) = 0 := by
  simp [survivorWeight]
