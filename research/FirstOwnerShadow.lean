import Init

/-!
# Erdős 460: first-owner congruence shadow

Core Lean 4.36 proof, independent of analytic imports. `AnchoredHistory` is the exact
pairwise-compatibility and greedy-maximality specification for offset histories.
The explicit `greedyOffsets` finite scan is used for two decidable boundary examples.
No pointwise divergence, bounded full-sum subsequence, or prime-band theorem is claimed.
-/
namespace Erdos460.PrimeBand


example {n a : Nat} (h : a ≤ n) : n - a + a = n := by omega

/-- The collision with the first accepted offset is determined by the offset difference. -/
theorem firstOwnerGcd {n a : Nat} (ha : 1 ≤ a) (han : a ≤ n) :
    Nat.gcd (n - a) (n - 1) = Nat.gcd (n - 1) (a - 1) := by
  have hsum : n - 1 = (n - a) + (a - 1) := by omega
  calc
    Nat.gcd (n - a) (n - 1) = Nat.gcd (n - a) (a - 1) := by
      rw [hsum, Nat.add_comm, Nat.gcd_add_self_right]
    _ = Nat.gcd (n - 1) (a - 1) := by
      rw [hsum, Nat.gcd_add_self_left]

/-- Exact first-owner rejection criterion. No heuristic or asymptotic inputs. -/
theorem firstOwnerExcludes {n a : Nat} (ha : 1 ≤ a) (han : a ≤ n)
    (h : 1 < Nat.gcd (n - 1) (a - 1)) :
    Nat.gcd (n - a) (n - 1) ≠ 1 := by
  rw [firstOwnerGcd ha han]
  omega

def compatible (n a : Nat) (A : List Nat) : Bool :=
  A.all (fun b => Nat.gcd (n - a) (n - b) == 1)

theorem compatible_iff (n a : Nat) (A : List Nat) :
    compatible n a A = true ↔ ∀ b, b ∈ A → Nat.gcd (n - a) (n - b) = 1 := by
  simp [compatible, List.all_eq_true, beq_iff_eq]

def scan (n : Nat) : Nat → List Nat
  | 0 => []
  | a + 1 =>
    let B := scan n a
    if compatible n a B then a :: B else B

theorem scan_invariant (n m : Nat) :
    (∀ b, b ∈ scan n m → b < m) ∧
    (∀ a b, a ∈ scan n m → b ∈ scan n m → a ≠ b →
        Nat.gcd (n - a) (n - b) = 1) ∧
    (∀ a, a < m →
        (∀ b, b ∈ scan n m → b < a → Nat.gcd (n - a) (n - b) = 1) →
        a ∈ scan n m) := by
  induction m with
  | zero =>
    simp [scan]
  | succ m ih =>
    obtain ⟨hr, hp, hg⟩ := ih
    let B := scan n m
    by_cases hc : compatible n m B = true
    · have heq : scan n (m + 1) = m :: B := by
        simp [scan, B, hc]
      rw [heq]
      constructor
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · omega
        · have := hr b hb
          omega
      constructor
      · intro a b ha hb hne
        rcases List.mem_cons.mp ha with heA | ha
        · subst a
          rcases List.mem_cons.mp hb with heB | hb
          · subst b
            exact False.elim (hne rfl)
          · exact (compatible_iff n m B).mp hc b hb
        · rcases List.mem_cons.mp hb with heB | hb
          · subst b
            rw [Nat.gcd_comm]
            exact (compatible_iff n m B).mp hc a ha
          · exact hp a b ha hb hne
      · intro a ha hcompat
        by_cases he : a = m
        · subst a
          exact List.mem_cons.mpr (Or.inl rfl)
        · have halt : a < m := by omega
          apply List.mem_cons.mpr
          right
          apply hg a halt
          intro b hb hblt
          exact hcompat b (List.mem_cons.mpr (Or.inr hb)) hblt
    · have heq : scan n (m + 1) = B := by
        simp [scan, B, hc]
      rw [heq]
      constructor
      · intro b hb
        have := hr b hb
        omega
      constructor
      · exact hp
      · intro a ha hcompat
        by_cases halt : a < m
        · exact hg a halt (fun b hb hblt => hcompat b hb hblt)
        · have he : a = m := by omega
          subst a
          have hnew : compatible n m B = true :=
            (compatible_iff n m B).mpr (fun b hb => hcompat b hb (hr b hb))
          exact False.elim (hc hnew)

def greedyOffsets (n : Nat) : List Nat := scan n n

/-- Prime offset seven is accepted even though the translate has small factor five. -/
theorem nonforcedPrimeAccepted : 7 ∈ greedyOffsets 12 := by decide

theorem nonforcedSmallDivisor : 5 ∣ (12 - 7) ∧ 5 ≤ 7 := by decide

/-- Prime offset eleven is blocked by the owner at offset one. -/
theorem primeElevenBlocked : 11 ∉ greedyOffsets 36 := by decide

theorem ownerOneAccepted : 1 ∈ greedyOffsets 36 := by decide

#print axioms firstOwnerGcd
#print axioms firstOwnerExcludes
#print axioms nonforcedPrimeAccepted
#print axioms primeElevenBlocked

/-- A finite offset history satisfying the exact anchored greedy rule (as a maximality
    condition), stated without invoking an external conjecture or any axioms. -/
structure AnchoredHistory (n : Nat) (A : List Nat) : Prop where
  anchor : 0 ∈ A
  inRange : ∀ a, a ∈ A → a < n
  compatible : ∀ a b, a ∈ A → b ∈ A → a ≠ b → Nat.gcd (n - a) (n - b) = 1
  greedy : ∀ a, 1 ≤ a → a < n →
    (∀ b, b ∈ A → b < a → Nat.gcd (n - a) (n - b) = 1) → a ∈ A

/-- The executable scan satisfies the complete chronological Greedy predicate for all n>0. -/
theorem scan_is_anchored (n : Nat) (hn : 0 < n) : AnchoredHistory n (scan n n) := by
  obtain ⟨hr, hp, hc⟩ := scan_invariant n n
  refine ⟨?_, hr, hp, ?_⟩
  · apply hc 0 hn
    intro b hb hblt
    omega
  · intro a ha han hcompatible
    exact hc a han hcompatible


/-- The canonical executable scan satisfies the anchored greedy specification. -/
theorem greedyOffsets_history (n : Nat) (hn : 0 < n) : AnchoredHistory n (greedyOffsets n) :=
  scan_is_anchored n hn

/-- Consecutive translates are always coprime. -/
theorem consecutiveCoprime {n : Nat} (hn : 0 < n) : Nat.gcd (n - 1) n = 1 := by
  have heq : n = 1 + (n - 1) := by omega
  calc
    Nat.gcd (n - 1) n = Nat.gcd (n - 1) (1 + (n - 1)) := congrArg (Nat.gcd (n - 1)) heq
    _ = Nat.gcd (n - 1) 1 := Nat.gcd_add_self_right (n - 1) 1
    _ = 1 := Nat.gcd_one_right (n - 1)

/-- Offset one belongs to every anchored greedy history for n ≥ 2. -/
theorem firstOwnerAccepted {n : Nat} {A : List Nat} (h : AnchoredHistory n A)
    (hn : 1 < n) : 1 ∈ A := by
  apply h.greedy 1 (by omega) hn
  intro b hb hb1
  have hb0 : b = 0 := by omega
  subst b
  simpa using consecutiveCoprime (by omega : 0 < n)

/-- Exact universal first-owner shadow for all actual greedy histories. -/
theorem ownerShadow {n a : Nat} {A : List Nat} (h : AnchoredHistory n A)
    (hn : 1 < n) (ha : 1 < a) (han : a < n)
    (hdiv : Nat.gcd (n - 1) (a - 1) ≠ 1) : a ∉ A := by
  intro hmem
  have h1 := firstOwnerAccepted h hn
  have hcop : Nat.gcd (n - a) (n - 1) = 1 :=
    h.compatible a 1 hmem h1 (by omega)
  have hc : Nat.gcd (n - a) (n - 1) ≠ 1 := by
    rw [firstOwnerGcd (by omega : 1 ≤ a) (by omega : a ≤ n)]
    exact hdiv
  exact hc hcop

/-- Offset 11 is shadowed at EVERY endpoint n = 5k+1 with k ≥ 3. -/
theorem fiveProgressionShadow (k : Nat) (hk : 3 ≤ k) :
    Nat.gcd ((5 * k + 1) - 1) (11 - 1) ≠ 1 := by
  have h5 : 5 ∣ Nat.gcd ((5 * k + 1) - 1) (11 - 1) := by
    apply Nat.dvd_gcd
    · refine ⟨k, ?_⟩
      omega
    · decide
  intro heq
  have hbad : 5 ∣ (1 : Nat) := heq ▸ h5
  exact (by decide : ¬ 5 ∣ (1 : Nat)) hbad

/-- Infinite arithmetic-progression obstruction, independent of other earlier owners. -/
theorem elevenRejectedOnProgression (k : Nat) (hk : 3 ≤ k) (A : List Nat)
    (h : AnchoredHistory (5 * k + 1) A) : 11 ∉ A := by
  exact ownerShadow h (by omega) (by omega) (by omega) (fiveProgressionShadow k hk)

#print axioms firstOwnerAccepted
#print axioms ownerShadow
#print axioms fiveProgressionShadow
#print axioms elevenRejectedOnProgression

/-- Every prime divisor of n-1 casts a complete congruence-class shadow from offset one.
    The statement works for any divisor p > 1; primality is unnecessary. -/
theorem residueShadow {n a p : Nat} {A : List Nat}
    (h : AnchoredHistory n A) (hn : 1 < n) (ha : 1 < a) (han : a < n)
    (hp : 1 < p) (hpn : p ∣ n - 1) (hpa : p ∣ a - 1) : a ∉ A := by
  have hG : p ∣ Nat.gcd (n - 1) (a - 1) := Nat.dvd_gcd hpn hpa
  have hnot : Nat.gcd (n - 1) (a - 1) ≠ 1 := by
    intro heq
    have hdivone : p ∣ 1 := heq ▸ hG
    have hle : p ≤ 1 := Nat.le_of_dvd (by decide : 0 < (1 : Nat)) hdivone
    omega
  exact ownerShadow h hn ha han hnot

#print axioms residueShadow

/-- The converse fails even after accounting for both offsets zero and one:
    at n=11, offset 2 is accepted and later blocks offset 8 via prime 3. -/
theorem laterOwnerFalsifiesConverse :
    Nat.gcd 11 8 = 1 ∧ Nat.gcd 10 7 = 1 ∧
    2 ∈ greedyOffsets 11 ∧ 8 ∉ greedyOffsets 11 := by decide

#print axioms laterOwnerFalsifiesConverse

/-- The infinite congruence-class obstruction applies to the actual executable scan. -/
theorem elevenRejectedExecutable (k : Nat) (hk : 3 ≤ k) :
    11 ∉ greedyOffsets (5 * k + 1) := by
  exact elevenRejectedOnProgression k hk _ (greedyOffsets_history _ (by omega))

#print axioms scan_invariant
#print axioms scan_is_anchored
#print axioms greedyOffsets_history
#print axioms elevenRejectedExecutable

/-- A rough cofactor is coprime to every translate less than z away.
    This is the exact arithmetic locality principle for the later-owner band. -/
theorem rough_gap_coprime {n a b z : Nat} (hba : b < a) (han : a ≤ n)
    (hgap : a - b ≤ z)
    (hrough : ∀ d : Nat, d ∣ n - a → d ≤ z → d = 1) :
    Nat.gcd (n - a) (n - b) = 1 := by
  have heq : n - b = (n - a) + (a - b) := by omega
  have hg : Nat.gcd (n - a) (n - b) = Nat.gcd (n - a) (a - b) := by
    rw [heq, Nat.add_comm, Nat.gcd_add_self_right]
  rw [hg]
  have hpos : 0 < a - b := by omega
  have hgb : Nat.gcd (n - a) (a - b) ≤ a - b :=
    Nat.le_of_dvd hpos (Nat.gcd_dvd_right (n - a) (a - b))
  have hbound : Nat.gcd (n - a) (a - b) ≤ z := Nat.le_trans hgb hgap
  exact hrough _ (Nat.gcd_dvd_left _ _) hbound

/-- All potential owners beyond z are automatically harmless in the first band.
    This leaves ONLY offsets 0,1 to check when the intervening band is empty. -/
theorem firstBandForcing {n a z : Nat} {A : List Nat} (h : AnchoredHistory n A)
    (ha : 1 ≤ a) (han : a < n) (hbound : a ≤ 2 * z)
    (hrough : ∀ d : Nat, d ∣ n - a → d ≤ z → d = 1)
    (hsmall : ∀ b, b ∈ A → b < a → b ≤ z → b = 0 ∨ b = 1)
    (hzero : Nat.gcd (n - a) n = 1)
    (hone : Nat.gcd (n - a) (n - 1) = 1) : a ∈ A := by
  apply h.greedy a ha han
  intro b hb hba
  by_cases hbz : b ≤ z
  · rcases hsmall b hb hba hbz with h0 | h1
    · subst b
      simpa using hzero
    · subst b
      simpa using hone
  · have hgap : a - b ≤ z := by omega
    exact rough_gap_coprime hba (by omega) hgap hrough

#print axioms rough_gap_coprime
#print axioms firstBandForcing

end Erdos460.PrimeBand
