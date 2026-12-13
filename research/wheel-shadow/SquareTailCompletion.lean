import WheelShadow

set_option autoImplicit false
set_option warningAsError true

/-!
Explicit even-square completions of the three-free mask.

The forcing argument is a core-only reproof of the positive signed-wheel
mechanism in research/shift-tail/ShiftTail.lean, PR #123. The additional
content is the quadratic completion preserving the mask from WheelShadow.
The unbounded reciprocal sum is a separate, written analytic corollary.
-/

namespace Erdos460.Acquisition.SquareTail

/-- A rejected shift is a gate: every prime strictly larger than it gives
a selected offset when all smaller primes see the endpoint as that shift.
This concerns the actual history, including the anchor at zero. -/
theorem prime_tail_forced {n s p : Nat} {S : Nat → Prop}
    (hG : Greedy n S) (hp : Prime p) (hsp : s < p)
    (hrange : s+p < n) (hshift : ¬ S s)
    (hw : ∀ q, Prime q → q ≤ s+p → q ∣ n-s) :
    S (s+p) := by
  refine (hG (s+p)).mpr ⟨hrange, ?_⟩
  intro c hca hc
  apply (coprime_iff_no_common_prime (by omega : 0 < n-(s+p))).mpr
  intro q hq hqa hqc
  have hgap := Nat.dvd_sub hqc hqa
  rw [show n-c-(n-(s+p))=s+p-c by omega] at hgap
  have hqle := Nat.le_of_dvd (by omega : 0 < s+p-c) hgap
  have hqp : q ∣ p := by
    have hd := Nat.dvd_sub (hw q hq (by omega)) hqa
    rw [show n-s-(n-(s+p))=p by omega] at hd
    exact hd
  have hqpEq : q = p := by
    rcases hp.2 q hqp with he | he
    · have := hq.1
      omega
    · exact he
  subst q
  obtain ⟨k,hk⟩ := hgap
  have hkpos : 0 < k := by
    by_cases hz : k = 0
    · rw [hz, Nat.mul_zero] at hk
      omega
    · omega
  have hklt : k < 2 := by
    by_cases htwo : 2 ≤ k
    · have hm := Nat.mul_le_mul_left p htwo
      rw [← hk] at hm
      omega
    · omega
  have hkone : k = 1 := by omega
  rw [hkone, Nat.mul_one] at hk
  have hcs : c = s := by omega
  exact hshift (by simpa [hcs] using hc)

/-- The ordinary factorial, kept core-only. -/
def fullProduct : Nat → Nat
  | 0 => 1
  | k+1 => (k+1) * fullProduct k

theorem fullProduct_spec (L : Nat) :
    0 < fullProduct L ∧ ∀ d, 0 < d → d ≤ L → d ∣ fullProduct L := by
  induction L with
  | zero =>
    refine ⟨by decide, ?_⟩
    intro d hd hL
    omega
  | succ L ih =>
    refine ⟨Nat.mul_pos (by omega) ih.1, ?_⟩
    intro d hd hL
    by_cases he : d = L+1
    · subst d
      exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih.2 d hd (by omega)) (Nat.dvd_mul_left _ _)

theorem fullProduct_ge (L : Nat) : L ≤ fullProduct L := by
  by_cases hz : L = 0
  · subst L
    decide
  · exact Nat.le_of_dvd (fullProduct_spec L).1
      ((fullProduct_spec L).2 L (by omega) (Nat.le_refl L))

def base (M : Nat) : Nat := 2 * (threeFreeProduct M * threeFreeProduct M)

def endpoint (M L : Nat) : Nat :=
  2 * ((threeFreeProduct M + fullProduct L) * (threeFreeProduct M + fullProduct L))

theorem base_pos (M : Nat) : 0 < base M := by
  have h := (threeFreeProduct_spec M).1
  exact Nat.mul_pos (by decide) (Nat.mul_pos h h)

theorem base_ge_M (M : Nat) : M ≤ base M := by
  let B := threeFreeProduct M
  have hB : 0 < B := (threeFreeProduct_spec M).1
  have hnear : M ≤ B+1 := by
    by_cases hmod : M%3 = 0
    · by_cases hz : M=0
      · omega
      · have hrem : (M-1)%3 ≠ 0 := by omega
        have hd := (threeFreeProduct_spec M).2.2 (M-1) (by omega) hrem
        have hl := Nat.le_of_dvd hB hd
        omega
    · have hd := (threeFreeProduct_spec M).2.2 M (Nat.le_refl M) hmod
      have hl := Nat.le_of_dvd hB hd
      omega
  have hsq : B ≤ B*B := by
    have h := Nat.mul_le_mul_left B (by omega : 1 ≤ B)
    simpa only [Nat.mul_one] using h
  change M ≤ 2*(B*B)
  omega

theorem endpoint_gt (M L : Nat) : L < endpoint M L := by
  let B := threeFreeProduct M
  let F := fullProduct L
  let d := B+F
  have hB : 0 < B := (threeFreeProduct_spec M).1
  have hF : 0 < F := (fullProduct_spec L).1
  have hFL : L ≤ F := fullProduct_ge L
  have hd : 0 < d := by dsimp [d]; omega
  have hdd : d ≤ d*d := by
    have h := Nat.mul_le_mul_left d (by omega : 1 ≤ d)
    simpa only [Nat.mul_one] using h
  change L < 2*(d*d)
  have hLd : L < d := by dsimp [d]; omega
  omega

theorem endpoint_base_gt (M L : Nat) : base M < endpoint M L := by
  let B := threeFreeProduct M
  let d := B + fullProduct L
  have hB : 0 < B := (threeFreeProduct_spec M).1
  have hF := (fullProduct_spec L).1
  have hBd : B < d := by dsimp [d]; omega
  have h1 := Nat.mul_lt_mul_of_pos_left hBd hB
  have h2 := Nat.mul_le_mul_right d (by omega : B ≤ d)
  have hh : B*B < d*d := by omega
  exact Nat.mul_lt_mul_of_pos_left hh (by decide : 0 < 2)

theorem endpoint_mod {M L q : Nat} (hq : q ∣ fullProduct L) :
    endpoint M L % q = base M % q := by
  have hF := Nat.dvd_iff_mod_eq_zero.mp hq
  simp only [endpoint, base, Nat.mul_mod, Nat.add_mod, hF,
    Nat.add_zero, Nat.mod_mod]

theorem endpoint_mod_prime {M L q : Nat} (hq : Prime q) (hqL : q ≤ L) :
    endpoint M L % q = base M % q := by
  exact endpoint_mod ((fullProduct_spec L).2 q (by have := hq.1; omega) hqL)

theorem dvd_sub_of_mod_eq {a b q : Nat} (he : a%q = b%q) : q ∣ a-b := by
  have ha := Nat.mod_add_div a q
  have hb := Nat.mod_add_div b q
  have hs : a-b = q*(a/q)-q*(b/q) := by omega
  rw [hs]
  exact Nat.dvd_sub (Nat.dvd_mul_right q (a/q)) (Nat.dvd_mul_right q (b/q))

theorem endpoint_period {M L q : Nat} (hq : Prime q) (hqL : q ≤ L) :
    q ∣ endpoint M L - base M :=
  dvd_sub_of_mod_eq (endpoint_mod_prime hq hqL)

theorem base_mod_three (M : Nat) : base M % 3 = 2 := by
  have hnz := (threeFreeProduct_spec M).2.1
  have hr : threeFreeProduct M % 3 = 1 ∨ threeFreeProduct M % 3 = 2 := by omega
  unfold base
  rw [Nat.mul_mod 2 (threeFreeProduct M * threeFreeProduct M) 3,
    Nat.mul_mod (threeFreeProduct M) (threeFreeProduct M) 3]
  rcases hr with hr | hr <;> rw [hr] <;> decide

theorem endpoint_mod_three {M L : Nat} (hL : 3 ≤ L) :
    endpoint M L % 3 = 2 := by
  have h := endpoint_mod (M := M) ((fullProduct_spec L).2 3 (by decide) hL)
  exact h.trans (base_mod_three M)

theorem endpoint_mask {M L q : Nat} (hML : M ≤ L) (hq : Prime q)
    (hqM : q ≤ M) (hne : q ≠ 3) : q ∣ endpoint M L := by
  have hq0 : 0 < q := by have := hq.1; omega
  have hmod : q%3 ≠ 0 := by
    intro hz
    rcases hq.2 3 (Nat.dvd_iff_mod_eq_zero.mpr hz) with h | h
    · omega
    · exact hne h.symm
  have hB := (threeFreeProduct_spec M).2.2 q hqM hmod
  have hF := (fullProduct_spec L).2 q hq0 (by omega)
  have hroot := Nat.dvd_add hB hF
  have hsq := Nat.dvd_trans hroot
    (Nat.dvd_mul_right (threeFreeProduct M + fullProduct L)
      (threeFreeProduct M + fullProduct L))
  exact Nat.dvd_trans hsq (Nat.dvd_mul_left _ 2)

theorem square_completion_spec {M L : Nat} (hML : M ≤ L) (hL : 3 ≤ L) :
    L < endpoint M L ∧ endpoint M L % 3 = 2 ∧
      ∀ q, Prime q → q ≤ M → q ≠ 3 → q ∣ endpoint M L :=
  ⟨endpoint_gt M L, endpoint_mod_three hL,
    fun q hq hqM hne => endpoint_mask (q := q) hML hq hqM hne⟩

/-- Exact actual prefix; the right side includes a=1 vacuously. -/
theorem square_completion_prefix {M L a : Nat} (hML : M ≤ L) (hL : 3 ≤ L)
    (ha : 0 < a) (haM : a ≤ M) :
    selected (endpoint M L) a ↔ ∀ q, Prime q → q ∣ a → q = 3 := by
  have hn := endpoint_gt M L
  exact mask_prefix_smooth (selected_greedy (endpoint M L))
    (endpoint_mod_three hL)
    (fun q hq hqM hne => endpoint_mask hML hq hqM hne)
    ha (by omega) haM

theorem square_shift_rejected {M L : Nat} {S : Nat → Prop}
    (hG : Greedy (endpoint M L) S) : ¬ S (base M) := by
  intro hs
  have hspos := base_pos M
  have hsn := ((hG (base M)).mp hs).1
  have h2n : 2 ∣ endpoint M L := Nat.dvd_mul_right 2 _
  have h2s : 2 ∣ base M := Nat.dvd_mul_right 2 _
  have h0 := greedy_zero hG (by omega : 0 < endpoint M L)
  exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2)
    (Nat.dvd_sub h2n h2s) (by simpa using h2n)
    (greedy_pairwise hG hs h0 (by omega))

/-- The full actual scan must include this prime family; the assertion is
not merely about an admissible assignment of prime owners. -/
theorem square_prime_forced {M L p : Nat} (hp : Prime p)
    (hsp : base M < p) (hpL : base M + p ≤ L) :
    selected (endpoint M L) (base M + p) := by
  have hn := endpoint_gt M L
  exact prime_tail_forced (selected_greedy (endpoint M L)) hp hsp (by omega)
    (square_shift_rejected (selected_greedy (endpoint M L)))
    (fun q hq hqa => endpoint_period hq (by omega))

/-- All these selected offsets lie past the cheap mask cutoff M. -/
theorem square_tail_forced {M L p : Nat} (hp : Prime p)
    (hsp : base M < p) (hpL : base M + p ≤ L) :
    M < base M + p ∧ base M + p < endpoint M L ∧
      selected (endpoint M L) (base M + p) := by
  have hM := base_ge_M M
  have hn := endpoint_gt M L
  exact ⟨by omega, by omega, square_prime_forced hp hsp hpL⟩


-- The ordinary product and all endpoint operations are kernel-evaluable.
example : fullProduct 5 = 120 := by decide
example : base 3 = 8 ∧ endpoint 3 3 = 128 := by decide
example : scan (endpoint 3 3) 4 = [0,1,3] := by decide
example : scan (endpoint 3 20) 21 = [0,1,3,5,7,9,19] := by decide
example : scan (endpoint 3 40) 41 =
    [0,1,3,5,7,9,19,21,25,27,31,37,39] := by decide

-- Smallest even-square counterexample to promoting the mask's 3/2
-- prefix bound to the full reciprocal sum: n=8, M=3.
example : scan 8 8 = [0,1,3,5,7] := by decide
example : 105/1 + 105/3 + 105/5 + 105/7 = 176 ∧ 2*176 > 3*105 := by decide

-- Missing rejected-shift hypothesis: the anchor owns the candidate.
example : scan 4 3 = [0,1] := by decide
-- Positive shift s=1 is selected, so candidate 1+2=3 is rejected.
example : scan 7 4 = [0,1,2] := by decide
-- Equality p=s is insufficient; anchor is a possible p-hit.
example : scan 8 5 = [0,1,3] := by decide
-- Composite p=4 is insufficient even with wheel and rejected shift s=2.
example : scan 32 7 = [0,1,3,5] := by decide
-- Without the wheel the rejected shift s=2 does not force p+s=5.
example : scan 10 6 = [0,1,3] := by decide

-- Perturbing the square root by 3 retains the M=3 mask but changes
-- its congruences at 5: the formerly forced a=8+17=25 is anchor-blocked.
example :
    let d := threeFreeProduct 3 + fullProduct 40 + 3
    2*(d*d)%3 = 2 ∧ 5 ∣ 2*(d*d) ∧ 5 ∣ (2*(d*d)-25) := by decide


#print axioms prime_tail_forced
#print axioms fullProduct_spec
#print axioms fullProduct_ge
#print axioms base_pos
#print axioms base_ge_M
#print axioms endpoint_gt
#print axioms endpoint_base_gt
#print axioms endpoint_mod
#print axioms endpoint_mod_prime
#print axioms dvd_sub_of_mod_eq
#print axioms endpoint_period
#print axioms base_mod_three
#print axioms endpoint_mod_three
#print axioms endpoint_mask
#print axioms square_completion_spec
#print axioms square_completion_prefix
#print axioms square_shift_rejected
#print axioms square_prime_forced
#print axioms square_tail_forced

end Erdos460.Acquisition.SquareTail
