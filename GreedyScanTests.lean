import GreedyScan

open Erdos460

-- Degenerate inputs and exhausted scan counters.
example : scan false 0 0 = ∅ := by decide
example : scan true 0 4 = ∅ := by decide
example : scan true 1 0 = ∅ := by decide
example : scan false 1 5 = ∅ := by decide
example : scan false 2 1 = {1} := by decide
example : scan true 2 1 = {1} := by decide

-- Offset-zero convention must affect the answer, not just metadata.
example : scan false 4 3 = {3,2,1} := by decide
example : scan true 4 3 = {3,1} := by decide
example : scan false 6 5 = {5,4,3,1} := by decide
example : scan true 6 5 = {5,1} := by decide

-- Prefix orientation, rejection after a shared prime, and saturation.
example : scan false 10 3 = {9,8,7} := by decide
example : scan true 10 3 = {9,7} := by decide
example : scan false 10 9 = {9,8,7,5,1} := by decide
example : scan true 10 9 = {9,7,1} := by decide
example : scan false 10 12 = scan false 10 9 := by decide

-- Check the universal theorem at the boundary, rather than using only
-- the numerical oracle.
example : Greedy false 0 (scan false 0 0) := scan_greedy false 0
example : Greedy true 1 (scan true 1 0) := scan_greedy true 1
