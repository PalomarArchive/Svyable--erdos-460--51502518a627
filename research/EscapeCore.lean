/- Core-only Lean certificates for research/Escape.md (Erdős 460 first window).
   No Mathlib import: builds with the pinned Lean 4.36.0 toolchain alone.
   Scope: the two finite levers behind tests 11 and 31, the shell
   charging count, q=3 window controls, and the strict-cutoff boundary.
   The Selberg shell estimate, CRT prescription, first-window theorem,
   and full divergence remain written/open. -/

import Init

namespace Erdos460Escape

/-- Test 31 (rough-forced core): a prime dividing two distinct marks
    `m < b` divides the difference, hence is at most `b - m`.
    Contrapositive: a mark `m` with no prime divisor `≤ n - m` cannot
    share a prime with any earlier mark `b ≤ n`, nor with the anchor `n`. -/
theorem prime_le_sub_of_dvd {p m b : Nat} (hm : m < b)
    (hpm : p ∣ m) (hpb : p ∣ b) : p ≤ b - m := by
  have hsub : p ∣ b - m := Nat.dvd_sub hpb hpm
  exact Nat.le_of_dvd (Nat.sub_pos_of_lt hm) hsub

/-- Test 11 (small-prime charging injection): on a pairwise coprime list
    of marks, any choice of a prime divisor per mark is injective.
    Hence marks carrying a prime factor `≤ z` inject into primes `≤ z`;
    in a shell `(A, 2A]` there are at most `z` of them. -/
theorem prime_choice_injective {l : List Nat} {f : Nat → Nat}
    (hcop : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → Nat.Coprime x y)
    (hprime : ∀ x ∈ l, 2 ≤ f x)
    (hdvd : ∀ x ∈ l, f x ∣ x) :
    ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y := by
  intro x hx y hy hxy
  by_cases hne : x = y
  · exact hne
  exfalso
  have h1 : Nat.Coprime x y := hcop x hx y hy hne
  have hdvd_y : f x ∣ y := hxy ▸ hdvd y hy
  have hgcd : f x ∣ Nat.gcd x y := Nat.dvd_gcd (hdvd x hx) hdvd_y
  rw [h1] at hgcd
  have := Nat.le_of_dvd (by decide) hgcd
  have h2 := hprime x hx
  omega

/-- Corollary form used by the shell count: the charged primes are
    distinct, so their number equals the number of charged marks. -/
theorem charged_primes_nodup {l : List Nat} {f : Nat → Nat}
    (hcop : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → Nat.Coprime x y)
    (hprime : ∀ x ∈ l, 2 ≤ f x)
    (hdvd : ∀ x ∈ l, f x ∣ x)
    (hnd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons]
    constructor
    · intro hmem
      rw [List.mem_map] at hmem
      obtain ⟨y, hy, hfy⟩ := hmem
      have hay : a = y := prime_choice_injective hcop hprime hdvd a (by simp) y (by simp [hy]) hfy.symm
      exact hnd.1 (hay ▸ hy)
    · exact ih (fun x hx y hy => hcop x (by simp [hx]) y (by simp [hy])) (fun x hx => hprime x (by simp [hx]))
        (fun x hx => hdvd x (by simp [hx])) hnd.2

/-- QA counting bound: a duplicate-free list of integers in `[2, z]`
    has at most `z - 1` entries. This is the cardinality step the shell
    argument needs after the charging injection; it was previously only
    asserted in prose ("at most z of them"). -/
theorem nodup_length_le_pred {l : List Nat} {z : Nat} (hnd : l.Nodup)
    (hlo : ∀ x ∈ l, 2 ≤ x) (hhi : ∀ x ∈ l, x ≤ z) : l.length ≤ z - 1 := by
  have hsub : l ⊆ List.range' 2 (z - 1) := by
    intro x hx
    rw [List.mem_range'_1]
    have h2 := hlo x hx
    have hz := hhi x hx
    omega
  have := hnd.length_le_of_subset hsub
  rwa [List.length_range'] at this

/-- QA shell count: pairwise coprime marks each carrying a chosen prime
    divisor `f x` with `2 ≤ f x ≤ z` number at most `z - 1` (hence at
    most `z`, as the shell estimate uses). -/
theorem charged_marks_count_le {l : List Nat} {f : Nat → Nat} {z : Nat}
    (hcop : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → Nat.Coprime x y)
    (hprime : ∀ x ∈ l, 2 ≤ f x)
    (hdvd : ∀ x ∈ l, f x ∣ x)
    (hle : ∀ x ∈ l, f x ≤ z)
    (hnd : l.Nodup) : l.length ≤ z - 1 := by
  have hmap : (l.map f).length ≤ z - 1 :=
    nodup_length_le_pred (charged_primes_nodup hcop hprime hdvd hnd)
      (by intro y hy; rw [List.mem_map] at hy; obtain ⟨x, hx, rfl⟩ := hy; exact hprime x hx)
      (by intro y hy; rw [List.mem_map] at hy; obtain ⟨x, hx, rfl⟩ := hy; exact hle x hx)
  rwa [List.length_map] at hmap

/-- QA anchor form of test 31: a prime dividing a mark `m` and any
    earlier mark or the anchor `b` with `m < b ≤ n` is at most `n - m`,
    i.e. at most the offset. -/
theorem prime_le_anchor_sub {p m b n : Nat} (hm : m < b) (hb : b ≤ n)
    (hpm : p ∣ m) (hpb : p ∣ b) : p ≤ n - m := by
  have h := prime_le_sub_of_dvd hm hpm hpb
  omega

/-- QA finite controls for the `q = 3` window (audit correction):
    offsets `1, 3, 5` are pairwise coprime with the anchor at both
    `n = 8` (marks `7, 5, 3`) and `n = 16` (marks `15, 13, 11`), while
    at `n = 10` offset `5` is NOT selectable: its mark `5` shares the
    factor `5` with the anchor. The earlier draft's "n = 8 versus 10"
    example was wrong; `16` is the correct all-rough comparison. -/
theorem window_q3_controls :
    Nat.Coprime (8 - 1) 8 ∧ Nat.Coprime (8 - 3) 8 ∧ Nat.Coprime (8 - 5) 8 ∧
    Nat.Coprime (8 - 1) (8 - 3) ∧ Nat.Coprime (8 - 1) (8 - 5) ∧
    Nat.Coprime (8 - 3) (8 - 5) ∧
    Nat.Coprime (16 - 1) 16 ∧ Nat.Coprime (16 - 3) 16 ∧ Nat.Coprime (16 - 5) 16 ∧
    Nat.Coprime (16 - 1) (16 - 3) ∧ Nat.Coprime (16 - 1) (16 - 5) ∧
    Nat.Coprime (16 - 3) (16 - 5) ∧
    Nat.Coprime (10 - 1) 10 ∧ Nat.Coprime (10 - 3) 10 ∧
    ¬ Nat.Coprime (10 - 5) 10 := by
  decide

/-- QA boundary control: offset `a = n` would give mark `0`, which is
    coprime to no anchor `n > 1`; the strict cutoff `a < n` is
    load-bearing, not cosmetic. -/
theorem offset_eq_anchor_mark_zero {n : Nat} (hn : 1 < n) :
    ¬ Nat.Coprime (n - n) n := by
  simp [Nat.Coprime, Nat.gcd_zero_left]
  omega

end Erdos460Escape

#print axioms Erdos460Escape.prime_le_sub_of_dvd
#print axioms Erdos460Escape.prime_choice_injective
#print axioms Erdos460Escape.charged_primes_nodup
#print axioms Erdos460Escape.nodup_length_le_pred
#print axioms Erdos460Escape.charged_marks_count_le
#print axioms Erdos460Escape.prime_le_anchor_sub
#print axioms Erdos460Escape.window_q3_controls
#print axioms Erdos460Escape.offset_eq_anchor_mark_zero
