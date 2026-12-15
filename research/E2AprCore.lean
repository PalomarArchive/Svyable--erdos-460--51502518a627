/-
Erdős #460 — E2 delayed acquisition / APR iteration: finite core.
Core-only Lean (no Mathlib), Lean 4.36.0.
Labels: PURE = this file (exit 0, standard axioms, zero sorry).
The analytic statements (active-sieve equidistribution, Mertens/Buchstab
asymptotics, bounded middle) are NOT proved here; they are named
hypotheses in E2AprIteration.md. No resolution is claimed.
-/

namespace E2Apr460

/-- Product of a list of naturals (prime-factor list of a rough offset). -/
def listProd : List Nat → Nat
  | [] => 1
  | x :: xs => x * listProd xs

theorem listProd_pos {xs : List Nat} (h : ∀ x ∈ xs, 0 < x) :
    0 < listProd xs := by
  induction xs with
  | nil => simp [listProd]
  | cons x xs ih =>
      simp only [listProd]
      exact Nat.mul_pos (h x (by simp))
        (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

/-- If every factor exceeds `Y`, then `Y ^ length < product`
(for a nonempty list; the empty list is the boundary case `1 = 1`). -/
theorem pow_length_lt_listProd {Y : Nat} :
    ∀ xs : List Nat, xs ≠ [] → (∀ x ∈ xs, Y < x) →
      Y ^ xs.length < listProd xs
  | [], hne, _ => absurd rfl hne
  | [x], _, h => by
      have hx : Y < x := h x (by simp)
      simp [listProd]
      omega
  | x :: y :: ys, _, h => by
      have hx : Y < x := h x (by simp)
      have hrest : Y ^ (y :: ys).length < listProd (y :: ys) :=
        pow_length_lt_listProd (y :: ys) (by simp)
          (fun z hz => h z (List.mem_cons_of_mem x hz))
      have hpos : 0 < listProd (y :: ys) :=
        listProd_pos (fun z hz => by
          have hz' := h z (List.mem_cons_of_mem x hz)
          omega)
      simp only [listProd, List.length_cons]
      -- Y^(k+1) = Y * Y^k < x * prod since Y < x and Y^k < prod, prod > 0
      have h1 : Y * Y ^ (y :: ys).length < x * listProd (y :: ys) := by
        apply Nat.mul_lt_mul_of_lt_of_le hx (Nat.le_of_lt hrest) hpos
      -- goal is Y ^ (length+1) < x * prod; pow_succ' rewrites the LHS
      rw [Nat.pow_succ']
      exact h1

/-- Block-j rough classification, factor-count face (APR iteration P1):
a `Y`-rough offset in block `j`, i.e. a product of primes `> Y` with
value `≤ Y^(j+1)`, has at most `j` prime factors.  For `j = 1` this is
the first-block primality of PR #50; for `j ≥ 2` semiprimes etc. enter
with `Ω(a) ≤ j`.  Boundary sharp: `49 = 7 * 7` is `5`-rough with
`Ω = 2` and `49 > 5^2`, so the bound cannot be improved to `j - 1`. -/
theorem factor_count_le {Y j : Nat} (hY : 2 ≤ Y) {xs : List Nat}
    (hfac : ∀ x ∈ xs, Y < x)
    (hval : listProd xs ≤ Y ^ (j + 1)) :
    xs.length ≤ j := by
  refine Nat.le_of_not_lt ?_
  intro hcon
  have hcon : j + 1 ≤ xs.length := hcon
  -- length ≥ j+1, list nonempty
  have hne : xs ≠ [] := by
    rintro rfl
    simp at hcon
  have hlt : Y ^ xs.length < listProd xs :=
    pow_length_lt_listProd xs hne hfac
  have hpow : Y ^ (j + 1) ≤ Y ^ xs.length :=
    Nat.pow_le_pow_right (by omega) hcon
  omega

/-- Witness location for a rejected rough offset in any block:
if `ell ∣ a - c` with `c < a` and `Y < ell`, then `Y < ell < a`.
(The hypothesis `Y < ell` is supplied in the note: for primorial `n`,
a witness `ell ≤ Y` would divide both `n` and the rough offset `a`.) -/
theorem witness_between {Y ell a c : Nat} (hc0 : 0 < c) (hc : c < a)
    (hdvd : ell ∣ a - c) (hY : Y < ell) :
    Y < ell ∧ ell < a := by
  refine ⟨hY, ?_⟩
  have hpos : 0 < a - c := by omega
  have hle : ell ≤ a - c := Nat.le_of_dvd hpos hdvd
  omega

/-- E2 consecutive-cofactor covering, arithmetic face (P2 of PR #51):
hits of a delayed prime `ell` are `h = r + s * ell` with
`n = ell * M + r`; a witness `q` coprime to `ell` dividing `n - h`
must divide the consecutive cofactor `M - s`.  Delay therefore forces
every cofactor `M, M-1, …, M-s` to carry an early-owned prime factor. -/
theorem cofactor_witness {n ell M r s q : Nat}
    (hn : n = ell * M + r) (hs : s ≤ M)
    (hcop : Nat.Coprime q ell)
    (hdvd : q ∣ n - (r + s * ell)) :
    q ∣ M - s := by
  have hfactor : n - (r + s * ell) = ell * (M - s) := by
    rw [hn]
    have h1 : s * ell ≤ M * ell := Nat.mul_le_mul_right ell hs
    have h2 : ell * M = M * ell := Nat.mul_comm ell M
    have h3 : ell * (M - s) = ell * M - ell * s := Nat.mul_sub ell M s
    have h4 : ell * s = s * ell := Nat.mul_comm ell s
    omega
  rw [hfactor] at hdvd
  exact hcop.dvd_of_dvd_mul_left hdvd

/-- Bonferroni pointwise inequality, scaled by 6 to stay in `Nat`:
for witness multiplicity `m`, `6·[m>0] + 3·m(m-1) ≤ 6m + m(m-1)(m-2)`,
with equality at `m ∈ {0,1,2,3}` and slack `(m-1)(m-2)(m-3)` after.
This is why charge `Q` alone (APR) is lossy and the overlap terms
`Q2, Q3` must be carried in any APR iteration. -/
theorem bonferroni_pointwise (m : Nat) :
    6 * (if m = 0 then 0 else 1) + 3 * (m * (m - 1)) ≤
      6 * m + m * (m - 1) * (m - 2) := by
  match m with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | k + 4 =>
      simp only [Nat.reduceSubDiff]
      have e1 : (k + 4) * (k + 3) = k * k + 7 * k + 12 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        omega
      have e2 : (k + 4) * (k + 3) * (k + 2)
          = k * k * k + 9 * (k * k) + 26 * k + 24 := by
        rw [e1, Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add,
          Nat.mul_add]
        have h1 : (7 * k) * k = 7 * (k * k) := by rw [Nat.mul_assoc]
        have h2 : k * k * k = k * (k * k) := by rw [Nat.mul_assoc]
        omega
      rw [e2, e1]
      simp
      omega

/-- Bonferroni block inequality, abstract Nat-scaled form:
if total rough mass splits `mu = A + B` and the overlap-corrected
charge bound `B + Q2 ≤ Q + Q3` holds (summed pointwise inequality),
then `mu + Q2 ≤ A + Q + Q3`, i.e. `A ≥ mu - Q + Q2 - Q3`.
Charge-only APR is the special case obtained by dropping `Q2, Q3`,
which the data in the note show is already false with margin `c/j`
at `j = 2` and false outright (negative margin) in the truncated
third block at `Y = 31`. -/
theorem accepted_ge_bonferroni {mu A B Q Q2 Q3 : Nat}
    (hsplit : mu = A + B)
    (hbonf : B + Q2 ≤ Q + Q3) :
    mu + Q2 ≤ A + Q + Q3 := by omega

/-- Dyadic grouping: if each of `L` block masses `t` in a dyadic range
satisfies `c ≤ M * t` (scaled `t ≥ c / M`), then `L * c ≤ M * (sum t)`.
With `L = 2^k`, `M = 2^(k+1)` this turns a per-block bound
`A_j ≥ c / j` into a constant contribution per dyadic range of `j`,
hence divergence like `log J` over `J` blocks. -/
def massSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + massSum xs

theorem dyadic_group {c M : Nat} :
    ∀ blocks : List Nat, (∀ t ∈ blocks, c ≤ M * t) →
      blocks.length * c ≤ M * massSum blocks
  | [], _ => by simp [massSum]
  | t :: ts, h => by
      have ht : c ≤ M * t := h t (by simp)
      have hts : ts.length * c ≤ M * massSum ts :=
        dyadic_group ts (fun x hx => h x (List.mem_cons_of_mem t hx))
      simp only [massSum, List.length_cons, Nat.succ_mul, Nat.mul_add]
      omega

/-- Inactive (E2-delayed) mass helps survivors, abstract face:
active harmonic mass `Phi` plus inactive mass `I` equals the total
prime harmonic mass `T` in range, so `Phi ≤ T` always; delay can only
decrease the charge a block must survive.  Bounded middle therefore
cannot be bought by delay alone in the block iteration — it needs
residue correlation (the P3/N2 gate), quantified in the note. -/
theorem active_le_total {Phi I T : Nat} (h : Phi + I = T) : Phi ≤ T := by
  omega

/-- Controls: positive, falsifier, boundary. -/
example : [7, 7].length ≤ 2 :=
  factor_count_le (Y := 5) (j := 2) (by decide) (by decide) (by decide)
-- boundary falsifier: 49 is 5-rough, composite, and 49 > 5^2 (j=1 fails)
example : ¬ (listProd [7, 7] ≤ 5 ^ (1 + 1)) := by decide
example : (11 : Nat) < 13 ∧ 13 < 107 :=
  witness_between (Y := 11) (ell := 13) (a := 107) (c := 81)
    (by decide) (by decide) (by decide) (by decide)
-- E2 cofactor control: n = 5*20+3, hit s=2 is 13, witness q=3 ∣ 90, 3 ∣ 18
example : (3 : Nat) ∣ 20 - 2 :=
  cofactor_witness (n := 103) (ell := 5) (M := 20) (r := 3) (s := 2)
    (q := 3) (by decide) (by decide) (by decide) (by decide)
example : 6 * 1 + 3 * (4 * 3) ≤ 6 * 4 + 4 * 3 * 2 :=
  bonferroni_pointwise 4
example : (4 : Nat) * 3 ≤ 2 * massSum [2, 2, 2, 2] :=
  dyadic_group [2, 2, 2, 2] (by decide)

#print axioms factor_count_le
#print axioms witness_between
#print axioms cofactor_witness
#print axioms bonferroni_pointwise
#print axioms accepted_ge_bonferroni
#print axioms dyadic_group
#print axioms active_le_total

end E2Apr460
