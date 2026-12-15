import Std

/-!
Exact integer replay for the self-rough odd-minus-even contrast in
`research/FullRoughResidueMeans.md`. This validates finite rational
endpoint brackets only; it does not prove the analytic limit.
-/

namespace FullRoughParityCertificate

def primeByTrialDivision (p : Nat) : Bool :=
  decide (2 ≤ p) &&
    (List.range p).all (fun d => decide (d < 2) || decide (p % d ≠ 0))

def primes : List Nat := (List.range 129).filter primeByTrialDivision

def primeProduct : Nat := primes.foldl (· * ·) 1

def factorial128 : Nat := (List.range 128).foldl (fun a j => a * (j + 1)) 1

def denominator : Nat := primeProduct * factorial128

def scaledTerm (d : Nat) : Nat :=
  let product := (primes.filter (fun p => decide (p ≤ d))).foldl
    (fun a p => (a / p) * (p - 1)) primeProduct
  2 * product * (factorial128 / d)

def alternating (last : Nat) : Int :=
  (List.range (last + 1)).foldl
    (fun s d =>
      if d < 2 then s
      else if d % 2 = 0 then s + Int.ofNat (scaledTerm d)
      else s - Int.ofNat (scaledTerm d)) 0

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

theorem prime_count : primes.length = 31 := by decide

theorem terms_decrease :
    (List.range 126).all (fun i => decide (scaledTerm (i + 3) < scaledTerm (i + 2))) = true := by
  decide

theorem contrast_lower :
    (396632 : Int) * Int.ofNat denominator ≤ 1000000 * alternating 127 := by decide

theorem contrast_upper :
    1000000 * alternating 128 ≤ (398412 : Int) * Int.ofNat denominator := by decide

#print axioms prime_count
#print axioms terms_decrease
#print axioms contrast_lower
#print axioms contrast_upper

end FullRoughParityCertificate
