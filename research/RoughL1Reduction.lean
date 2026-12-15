module

public import Mathlib.Tactic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Filter.AtTopBot.Tendsto

@[expose] public section

open scoped BigOperators
open Filter

namespace Erdos460.RoughL1

/-!
# Rough pointwise divergence (L1) — CERTIFIED REDUCTION, not a solution

**Status: REDUCTION.** This file does NOT prove Erdős 460, and does NOT prove
the rough pointwise divergence `R(n) → ∞` (called L1 in
`research/RoughL1Spec.md`). It proves, with zero `sorry` and standard axioms
only, that L1 follows from a single isolated missing lemma — the uniform
small-offset lower bound `T(n) → ∞` — and that any falsifying sequence for
`R` must already falsify `T`. The missing lemma is stated as a named
hypothesis in `rough_tendsto_of_trunc_tendsto`, never as an axiom or sorry.

**Definitions are verbatim copies** of `Challenge.lean` (`Rough`,
`roughSet`, `weight`) so this file is self-contained and needs no lib
import; the identification is by the copied text. `truncWeight` is the
small-offset part `T(n)`: the sum over rough `m` with `(n - m)^2 < n`,
i.e. offsets `d < √n`.

**Two corrections to the parked design** (`460-PARKED-STATE.md` §4),
found while formalising:
- `prime_only_of_sq_le` needs the extra hypothesis `m < n`: without it,
  `n - m = 0` (natural subtraction) and `Rough m 0` holds trivially, so
  the design's statement is false (counterexample `m = 4, n = 0`).
- `primorial_kill` needs the extra hypothesis `d < n`: the step
  `p ∣ n - d` via `Nat.dvd_sub'` requires `d ≤ n`.

**New step (Dec 12): exact primorial kill length / next-prime escape**
(`next_prime_escape`, `kill_length_exact`, `truncWeight_ge_escape`).
The primorial kill cannot be extended one offset further: if every prime
`< q` divides `n`, `q` is prime and `q ∤ n`, then offset `q` itself is
rough, so the initial killed segment is exactly `2 ≤ d < q`, and when
`q^2 < n` this selected offset alone gives `T(n) ≥ 1/q`. This kills the
route "extend the primorial kill past the next prime" exactly; it does
NOT give divergence (`1/q → 0` along primorials) and the flip lemma
remains `T(n) → ∞` uniformly.

**Inverse framing.** Assume the best bound is sharp: the density-one rough
divergence (written-only, `research/RoughDensityDivergence.md`) says `R(n)`
is large for most `n`. If `R(n) → ∞` were sharp in the strong sense, the
forced shape of a falsifying sequence is pinned by this file: it must live
entirely in the small-offset part `T(n)` (theorem 6), and it must defeat
the primorial kill at every scale (theorem 7 certifies the kill stops at
`d = 16` for `n = 30030` while `√30030 ≈ 173`). The C sweep
(`~/workspace/inverse-path/matrix-extension/460/`, all-`n` to 1.1M) finds
no such sequence: block minima rise slowly (`≈ 1.99` at 550k–1.1M) and the
kill length `K` grows like `log n`, never like `√n`.
-/

/-- A number has no prime factor at most the cutoff (1 is always rough).
Verbatim copy of `Erdos460.Rough` in `Challenge.lean`. -/
def Rough (m y : ℕ) : Prop :=
  m = 1 ∨ ∀ p : ℕ, p.Prime → p ∣ m → y < p

/-- Translated integers `m = n - a` corresponding to the forced rough offsets.
Verbatim copy of `Erdos460.roughSet` in `Challenge.lean`. -/
noncomputable def roughSet (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico 1 n).filter fun m ↦ Rough m (n - m)

/-- Shifted reciprocal weight of the translated set.
Verbatim copy of `Erdos460.weight` in `Challenge.lean`. -/
noncomputable def weight (n : ℕ) (A : Finset ℕ) : ℝ :=
  ∑ m ∈ A, 1 / ((n - m : ℕ) : ℝ)

/-- The rough sum `R(n)`. -/
noncomputable def roughSum (n : ℕ) : ℝ := weight n (roughSet n)

/-- The small-offset part `T(n)`: rough `m` with `(n - m)^2 < n`, i.e.
offsets `d < √n`. This is the whole ballgame for L1: the large-offset part
is `O(1)` (only primes contribute there). -/
noncomputable def truncWeight (n : ℕ) : ℝ :=
  weight n ((roughSet n).filter fun m ↦ (n - m) ^ 2 < n)

/-- No `m` with `1 < m < n / 2` is rough: its least prime factor is
`≤ m < n - m`. -/
theorem not_rough_of_lt_half {m n : ℕ} (hm : 1 < m) (h : 2 * m < n) :
    ¬ Rough m (n - m) := by
  intro hr
  rcases hr with h1 | h2
  · omega
  · have hpm : (Nat.minFac m).Prime := Nat.minFac_prime (by omega : m ≠ 1)
    have hdvd : Nat.minFac m ∣ m := Nat.minFac_dvd m
    have hle : Nat.minFac m ≤ m := Nat.le_of_dvd (by omega) hdvd
    have hlt := h2 _ hpm hdvd
    have hlt' : m < n - m := by omega
    omega

/-- A composite `m` with `n ≤ (n - m)^2` is not rough: its least prime
factor `p` satisfies `p^2 ≤ m < (n - m)^2`, hence `p < n - m`.
Needs `m < n` (see header: without it the statement is false). -/
theorem prime_only_of_sq_le {m n : ℕ} (hm1 : 1 < m) (hmn : m < n)
    (hsq : n ≤ (n - m) ^ 2) (hcomp : ¬ m.Prime) :
    ¬ Rough m (n - m) := by
  intro hr
  rcases hr with h1 | h2
  · omega
  · have hpp : (Nat.minFac m).Prime := Nat.minFac_prime (by omega : m ≠ 1)
    have hdvd : Nat.minFac m ∣ m := Nat.minFac_dvd m
    have hpsq : (Nat.minFac m) ^ 2 ≤ m := by
      obtain ⟨k, hk⟩ := hdvd
      have hk1 : k ≠ 1 := by
        rintro rfl
        apply hcomp
        rw [hk, mul_one]
        exact hpp
      have hk2 : 2 ≤ k := by
        rcases Nat.eq_zero_or_pos k with h0 | hpos
        · simp [h0] at hk
          omega
        · omega
      have hq : (Nat.minFac k).Prime := Nat.minFac_prime (by omega : k ≠ 1)
      have hqk : Nat.minFac k ∣ k := Nat.minFac_dvd k
      have hkm : Nat.minFac k ∣ m := by
        have h := dvd_mul_of_dvd_left hqk (Nat.minFac m)
        rwa [mul_comm, ← hk] at h
      have hpq : Nat.minFac m ≤ Nat.minFac k :=
        Nat.minFac_le_of_dvd hq.two_le hkm
      have hkq : Nat.minFac k ≤ k := Nat.le_of_dvd (by omega) hqk
      calc (Nat.minFac m) ^ 2 = Nat.minFac m * Nat.minFac m := by ring
        _ ≤ Nat.minFac m * k := Nat.mul_le_mul_left _ (le_trans hpq hkq)
        _ = m := hk.symm
    have hlt := h2 _ hpp hdvd
    have h2lt : (Nat.minFac m) ^ 2 < (n - m) ^ 2 :=
      lt_of_le_of_lt hpsq (by omega : m < (n - m) ^ 2)
    have hple : Nat.minFac m < n - m := by
      by_contra hc
      have hc : n - m ≤ Nat.minFac m := Nat.le_of_not_lt hc
      have hle2 : (n - m) ^ 2 ≤ (Nat.minFac m) ^ 2 := by
        rw [pow_two, pow_two]
        exact Nat.mul_le_mul hc hc
      omega
    omega

/-- Primorial kill: if every prime `≤ D` divides `n`, then every offset
`1 < d ≤ D` (with `d < n` and `n - d ≠ 1`) is non-rough. The only rough
`m` with offset `≤ D` is `m = n - 1` (`d = 1`). -/
theorem primorial_kill {D d n : ℕ} (hdiv : ∀ p : ℕ, p.Prime → p ≤ D → p ∣ n)
    (hd1 : 1 < d) (hdD : d ≤ D) (_hdn : d < n) (hne : n - d ≠ 1) :
    ¬ Rough (n - d) d := by
  intro hr
  rcases hr with h1 | h2
  · exact hne h1
  · have hpp : (Nat.minFac d).Prime := Nat.minFac_prime (by omega : d ≠ 1)
    have hpd : Nat.minFac d ∣ d := Nat.minFac_dvd d
    have hple : Nat.minFac d ≤ d := Nat.le_of_dvd (by omega) hpd
    have hpn : Nat.minFac d ∣ n := hdiv _ hpp (le_trans hple hdD)
    have hpsub : Nat.minFac d ∣ n - d := Nat.dvd_sub hpn hpd
    have hlt := h2 _ hpp hpsub
    omega

/-- The small-offset part is a sub-sum of the rough sum. -/
theorem trunc_le_rough (n : ℕ) : truncWeight n ≤ roughSum n := by
  unfold truncWeight roughSum weight
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.filter_subset _ _
  · intro m _ _
    positivity

/-- **The reduction (theorem 5 of the parked design).** If the small-offset
part diverges, the rough sum diverges. The single missing lemma for L1 is
exactly `Tendsto truncWeight atTop atTop`. -/
theorem rough_tendsto_of_trunc_tendsto
    (h : Filter.Tendsto truncWeight Filter.atTop Filter.atTop) :
    Filter.Tendsto roughSum Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop] at h ⊢
  intro b
  filter_upwards [h b] with n hn
  exact le_trans hn (trunc_le_rough n)

/-- **Falsification pins to `T` (theorem 6).** Any sequence with `R`
bounded must already have `T` bounded: a falsification of L1 is a
falsification of the small-offset part. -/
theorem trunc_frequently_bounded_of_rough_frequently_bounded {C : ℝ}
    (h : ∀ K : ℕ, ∃ n ≥ K, roughSum n ≤ C) :
    ∀ K : ℕ, ∃ n ≥ K, truncWeight n ≤ C := by
  intro K
  obtain ⟨n, hnK, hnC⟩ := h K
  exact ⟨n, hnK, le_trans (trunc_le_rough n) hnC⟩

/-- Finite data point (theorem 7): the primorial kill at `n = 30030`
stops at `d = 16`, while `√30030 ≈ 173`. -/
theorem kill_sixteen : ∀ d : ℕ, 2 ≤ d → d ≤ 16 → ¬ Rough (30030 - d) d := by
  intro d hd2 hd16
  have hdiv : ∀ p : ℕ, p.Prime → p ≤ 16 → p ∣ 30030 := by
    intro p hp hp16
    have hp2 := hp.two_le
    interval_cases p <;> first | (exfalso; exact absurd hp (by decide)) | norm_num
  exact primorial_kill (D := 16) hdiv (by omega) hd16 (by omega) (by omega)

/-- Finite data point (theorem 7, continued): offset `17` is rough at
`n = 30030`, since `30030 - 17 = 30013` is prime. -/
theorem rough_seventeen : Rough (30030 - 17) 17 := by
  have h30013 : Nat.Prime 30013 := by norm_num
  unfold Rough
  right
  intro p hp hpdvd
  have hpdvd' : p ∣ 30013 := hpdvd
  have hpeq : p = 30013 := (Nat.prime_dvd_prime_iff_eq hp h30013).mp hpdvd'
  rw [hpeq]
  norm_num

/-- **Next-prime escape (new, Dec 12).** If every prime `< q` divides `n`,
`q` is prime, `q ∤ n`, `q < n` and `n - q ≠ 1`, then offset `q` is rough.
Hence a primorial-style kill of the initial offsets stops exactly at the
next prime: it cannot be extended to `d = q`. -/
theorem next_prime_escape {q n : ℕ} (hq : q.Prime)
    (hdiv : ∀ p : ℕ, p.Prime → p < q → p ∣ n) (hqn : ¬ q ∣ n)
    (hqn2 : q < n) (hne : n - q ≠ 1) :
    Rough (n - q) q := by
  right
  intro p hp hpdvd
  by_contra hle
  have hple : p ≤ q := Nat.le_of_not_lt hle
  rcases lt_or_eq_of_le hple with hlt | heq
  · have hpn : p ∣ n := hdiv p hp hlt
    have hpq : p ∣ q := by
      have h := Nat.dvd_sub hpn hpdvd
      rwa [Nat.sub_sub_self (le_of_lt hqn2)] at h
    have : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
    omega
  · subst heq
    apply hqn
    have h := Nat.dvd_add hpdvd (dvd_refl _)
    rwa [Nat.sub_add_cancel (le_of_lt hqn2)] at h

/-- **Exact kill length.** Under the escape hypotheses, every offset
`2 ≤ d < q` is non-rough and offset `q` is rough: the initial killed
segment has length exactly `q - 1` (offsets `2, …, q-1`). -/
theorem kill_length_exact {q n : ℕ} (hq : q.Prime)
    (hdiv : ∀ p : ℕ, p.Prime → p < q → p ∣ n) (hqn : ¬ q ∣ n)
    (hqn2 : q < n) (hne : n - q ≠ 1) :
    (∀ d : ℕ, 2 ≤ d → d < q → ¬ Rough (n - d) d) ∧ Rough (n - q) q := by
  constructor
  · intro d hd2 hdq
    exact primorial_kill (D := q - 1)
      (fun p hp hpq => hdiv p hp (by omega)) (by omega) (by omega)
      (by omega) (by omega)
  · exact next_prime_escape hq hdiv hqn hqn2 hne

/-- **Selected-offset lower bound.** When moreover `q^2 < n`, the single
escaped offset `q` lies in the small-offset part, so `T(n) ≥ 1/q`.
Along primorials `q` is the next prime, so this is `~1/Y`: an exact
floor, not divergence. The flip lemma remains `T(n) → ∞`. -/
theorem truncWeight_ge_escape {q n : ℕ} (hq : q.Prime)
    (hdiv : ∀ p : ℕ, p.Prime → p < q → p ∣ n) (hqn : ¬ q ∣ n)
    (hqn2 : q < n) (hne : n - q ≠ 1) (hsq : q ^ 2 < n) :
    1 / (q : ℝ) ≤ truncWeight n := by
  have hrough : Rough (n - q) q := next_prime_escape hq hdiv hqn hqn2 hne
  have hmem : n - q ∈ (roughSet n).filter (fun m ↦ (n - m) ^ 2 < n) := by
    rw [Finset.mem_filter]
    constructor
    · classical
      unfold roughSet
      rw [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨Nat.sub_pos_of_lt hqn2, Nat.sub_lt (by omega) hq.pos⟩, ?_⟩
      rwa [Nat.sub_sub_self (le_of_lt hqn2)]
    · have : n - (n - q) = q := Nat.sub_sub_self (le_of_lt hqn2)
      rw [this]
      exact hsq
  unfold truncWeight weight
  have hterm : (1 : ℝ) / ((n - (n - q) : ℕ) : ℝ) = 1 / (q : ℝ) := by
    rw [Nat.sub_sub_self (le_of_lt hqn2)]
  rw [← hterm]
  exact Finset.single_le_sum (f := fun m => (1 : ℝ) / ((n - m : ℕ) : ℝ)) (fun m _ => by positivity) hmem

/-- Finite control: at `n = 30030 = 2·3·5·7·11·13`, `q = 17` is the next
prime, so the kill length is exactly `16` and `T(30030) ≥ 1/17`. -/
theorem kill_length_30030 :
    (∀ d : ℕ, 2 ≤ d → d < 17 → ¬ Rough (30030 - d) d) ∧
    Rough (30030 - 17) 17 ∧ 1 / (17 : ℝ) ≤ truncWeight 30030 := by
  have hdiv : ∀ p : ℕ, p.Prime → p < 17 → p ∣ 30030 := by
    intro p hp hp17
    have hp2 := hp.two_le
    interval_cases p <;> first | (exfalso; exact absurd hp (by decide)) | norm_num
  have hq : Nat.Prime 17 := by norm_num
  have hqn : ¬ 17 ∣ 30030 := by norm_num
  obtain ⟨h1, h2⟩ := kill_length_exact hq hdiv hqn (by norm_num) (by norm_num)
  exact ⟨h1, h2, truncWeight_ge_escape hq hdiv hqn (by norm_num)
    (by norm_num) (by norm_num)⟩


end Erdos460.RoughL1

#print axioms Erdos460.RoughL1.not_rough_of_lt_half
#print axioms Erdos460.RoughL1.prime_only_of_sq_le
#print axioms Erdos460.RoughL1.primorial_kill
#print axioms Erdos460.RoughL1.trunc_le_rough
#print axioms Erdos460.RoughL1.rough_tendsto_of_trunc_tendsto
#print axioms Erdos460.RoughL1.trunc_frequently_bounded_of_rough_frequently_bounded
#print axioms Erdos460.RoughL1.kill_sixteen
#print axioms Erdos460.RoughL1.rough_seventeen
#print axioms Erdos460.RoughL1.next_prime_escape
#print axioms Erdos460.RoughL1.kill_length_exact
#print axioms Erdos460.RoughL1.truncWeight_ge_escape
#print axioms Erdos460.RoughL1.kill_length_30030
