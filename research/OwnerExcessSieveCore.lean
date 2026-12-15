/-
Erdős #460 — owner excess, histogram, APR and sieve interfaces.

First-principles finite core, core-only Lean 4.36.0 (no imports).
All masses are Nat-scaled: multiply rational masses by a common
denominator before applying these lemmas.  This avoids the Rat
`decide` irreducibility trap and makes every inequality exact.

What is PURE here (exit 0, standard axioms, zero sorry):
  * excess transfer and heavy/light excess splitting for owners;
  * light-owner charge in cross-multiplied scaled form;
  * product budget: high multiplicity + bounded delay forces
    a^m ≤ K^m * prod p, hence a^m ≤ K^m * n when prod p ≤ n;
  * owner histogram Markov bounds (multiplicity and excess tails);
  * two-way histogram partition;
  * prime-owner uniqueness from pairwise-coprime selected marks;
  * CRT activation cost: pairwise-coprime prime divisors of n have
    product dividing n, hence product ≤ n;
  * E2 delay: a prime dividing two consecutive-cofactor hits is at
    most their separation;
  * finite Fubini (sieve double-counting interface);
  * APR dyadic block composition from per-block c/j bounds;
  * the excess/APR collision algebra.

What is NOT proved here: the excess lemma
  sum_a max(H_a - sqrt(log Y)/a, 0) = o(log Y),
APR / active-residue correlation, Mertens/Buchstab/Selberg analytic
inputs, bounded middle, or divergence.  Those remain named open
hypotheses in the companion note.  No resolution is claimed.
-/

namespace OwnerExcessSieve460

/-- Sum of a list of naturals (scaled masses, counts, charges). -/
def sumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNat xs

/-- Product of a list of naturals (assigned primes of one owner). -/
def prodNat : List Nat → Nat
  | [] => 1
  | x :: xs => x * prodNat xs

theorem sumNat_nil : sumNat [] = 0 := rfl

theorem sumNat_cons (x : Nat) (xs : List Nat) :
    sumNat (x :: xs) = x + sumNat xs := rfl

theorem prodNat_nil : prodNat [] = 1 := rfl

theorem prodNat_cons (x : Nat) (xs : List Nat) :
    prodNat (x :: xs) = x * prodNat xs := rfl

/-- Pointwise bound summed: every term at most `B` gives
`sum ≤ length * B`.  The histogram workhorse. -/
theorem sumNat_le_length_mul {B : Nat} :
    ∀ xs : List Nat, (∀ x ∈ xs, x ≤ B) →
      sumNat xs ≤ xs.length * B
  | [], _ => by simp [sumNat]
  | x :: xs, h => by
      have hx : x ≤ B := h x (by simp)
      have hxs : sumNat xs ≤ xs.length * B :=
        sumNat_le_length_mul xs
          (fun y hy => h y (List.mem_cons_of_mem x hy))
      simp only [sumNat, List.length_cons, Nat.succ_mul]
      omega

/-- Pointwise comparison of two lists of equal length, summed. -/
theorem sumNat_le_sumNat {α : Type} {f g : α → Nat} :
    ∀ xs : List α, (∀ x ∈ xs, f x ≤ g x) →
      sumNat (xs.map f) ≤ sumNat (xs.map g)
  | [], _ => by simp [sumNat]
  | x :: xs, h => by
      have hx : f x ≤ g x := h x (by simp)
      have hxs : sumNat (xs.map f) ≤ sumNat (xs.map g) :=
        sumNat_le_sumNat xs
          (fun y hy => h y (List.mem_cons_of_mem x hy))
      simp only [List.map_cons, sumNat]
      omega

/-- Scaling a sum: `c * sum xs = sum (c * ·) xs`. -/
theorem mul_sumNat (c : Nat) :
    ∀ xs : List Nat, c * sumNat xs = sumNat (xs.map (fun x => c * x))
  | [] => by simp [sumNat]
  | x :: xs => by
      simp only [sumNat, List.map_cons]
      rw [Nat.mul_add, mul_sumNat c xs]

/-- Sum of pointwise sums splits (sieve charge bookkeeping). -/
theorem sumNat_map_add {α : Type} (f g : α → Nat) :
    ∀ xs : List α,
      sumNat (xs.map (fun x => f x + g x)) =
        sumNat (xs.map f) + sumNat (xs.map g)
  | [] => by simp [sumNat]
  | x :: xs => by
      simp only [List.map_cons, sumNat]
      rw [sumNat_map_add f g xs]
      omega

theorem sumNat_map_zero {α : Type} :
    ∀ xs : List α, sumNat (xs.map (fun _ => 0)) = 0
  | [] => rfl
  | _ :: xs => by
      simp only [List.map_cons, sumNat, Nat.zero_add]
      exact sumNat_map_zero xs

/-- Two-way histogram partition: splitting owners by any Bool
predicate (heavy/light, multiplicity above/below `K`, delay
above/below a threshold) neither creates nor destroys mass. -/
theorem sumNat_filter_add {α : Type} (p : α → Bool) (f : α → Nat) :
    ∀ xs : List α,
      sumNat ((xs.filter p).map f) +
        sumNat ((xs.filter (fun x => !p x)).map f) =
      sumNat (xs.map f)
  | [] => by simp [sumNat]
  | x :: xs => by
      have ih := sumNat_filter_add p f xs
      by_cases hp : p x = true
      · simp [List.filter, hp, sumNat]
        omega
      · have hp' : p x = false := by
          cases h : p x with
          | false => rfl
          | true => exact absurd h hp
        simp [List.filter, hp', sumNat]
        omega

/-- Markov histogram bound: owners with value `> t` are few.
`(count of x > t) * (t+1) ≤ total`.  With values = multiplicities
this bounds high-multiplicity owners; with values = scaled excess
it bounds the excess tail. -/
theorem count_gt_mul_le_sumNat (t : Nat) :
    ∀ xs : List Nat,
      (xs.filter (fun x => t < x)).length * (t + 1) ≤ sumNat xs
  | [] => by simp [sumNat]
  | x :: xs => by
      have ih := count_gt_mul_le_sumNat t xs
      by_cases hx : t < x
      · have hfil : (x :: xs).filter (fun y => t < y) =
            x :: xs.filter (fun y => t < y) := by
          simp [List.filter, hx]
        rw [hfil]
        simp only [List.length_cons, Nat.succ_mul, sumNat]
        omega
      · have hfil : (x :: xs).filter (fun y => t < y) =
            xs.filter (fun y => t < y) := by
          simp [List.filter, hx]
        rw [hfil]
        simp only [sumNat]
        omega

/-! ## Owner excess: transfer and heavy/light split -/

/-- Scaled owner mass split into light primes (delay `a ≤ K*p`),
heavy primes (delay `a > K*p`, the E2-delayed part), and the
allowance `T/a` at the same scale.  Excess is truncated
subtraction, exactly `max (H - T/a) 0` after scaling. -/
structure OwnerMass where
  light : Nat
  heavy : Nat
  allowance : Nat

namespace OwnerMass

def total (o : OwnerMass) : Nat := o.light + o.heavy

def excess (o : OwnerMass) : Nat := o.total - o.allowance

def lightExcess (o : OwnerMass) : Nat := o.light - o.allowance

/-- Transfer, pointwise: `H_a ≤ T/a + excess_a` at scale. -/
theorem total_le_allowance_add_excess (o : OwnerMass) :
    o.total ≤ o.allowance + o.excess := by
  unfold excess
  omega

/-- Heavy mass passes through excess at most once:
`excess_a ≤ heavy_a + lightExcess_a`.  This is the exact finite
decomposition behind "excess = heavy-delay mass + light excess". -/
theorem excess_le_heavy_add_lightExcess (o : OwnerMass) :
    o.excess ≤ o.heavy + o.lightExcess := by
  unfold excess lightExcess total
  omega

/-- A light owner inside its allowance contributes no light excess. -/
theorem lightExcess_eq_zero_of_le {o : OwnerMass}
    (h : o.light ≤ o.allowance) : o.lightExcess = 0 := by
  unfold lightExcess
  omega

end OwnerMass

/-- Transfer summed over owners:
`sum H_a ≤ sum (T/a) + sum excess_a` at common scale.
With `sum H_a ≥ c log Y` (written, PR #43) and
`sum (T/a) = T * M(Y)`, small excess forces `M(Y)` large. -/
theorem sum_total_le (owners : List OwnerMass) :
    sumNat (owners.map OwnerMass.total) ≤
      sumNat (owners.map OwnerMass.allowance) +
        sumNat (owners.map OwnerMass.excess) := by
  have h := sumNat_le_sumNat (f := OwnerMass.total)
    (g := fun o => o.allowance + o.excess) owners
    (fun o _ => o.total_le_allowance_add_excess)
  refine Nat.le_trans h ?_
  rw [sumNat_map_add]
  exact Nat.le_refl _

/-- Excess split summed: total excess is at most heavy-delay mass
plus light excess.  Controlling the two summands separately is
the whole excess-lemma attack surface. -/
theorem sum_excess_le (owners : List OwnerMass) :
    sumNat (owners.map OwnerMass.excess) ≤
      sumNat (owners.map OwnerMass.heavy) +
        sumNat (owners.map OwnerMass.lightExcess) := by
  have h := sumNat_le_sumNat (f := OwnerMass.excess)
    (g := fun o => o.heavy + o.lightExcess) owners
    (fun o _ => o.excess_le_heavy_add_lightExcess)
  refine Nat.le_trans h ?_
  rw [sumNat_map_add]
  exact Nat.le_refl _

/-- If every owner's light part is inside allowance (the
`light_charge` regime at `T = K^2`), excess is heavy mass only. -/
theorem sum_excess_le_heavy_of_light_le {owners : List OwnerMass}
    (h : ∀ o ∈ owners, o.light ≤ o.allowance) :
    sumNat (owners.map OwnerMass.excess) ≤
      sumNat (owners.map OwnerMass.heavy) := by
  refine Nat.le_trans (sum_excess_le owners) ?_
  have hzero : sumNat (owners.map OwnerMass.lightExcess) = 0 := by
    induction owners with
    | nil => simp [sumNat]
    | cons o os ih =>
        have ho : o.lightExcess = 0 :=
          OwnerMass.lightExcess_eq_zero_of_le (h o (by simp))
        have hos : sumNat (os.map OwnerMass.lightExcess) = 0 :=
          ih (fun x hx => h x (List.mem_cons_of_mem o hx))
        simp [sumNat, ho, hos]
  omega

/-! ## Light charge and product budget -/

/-- Light charge, cross-multiplied scaled form.  `ws` are scaled
reciprocal weights `L/p` at common denominator `L`; the hypothesis
`a * w ≤ K * L` is exactly `a ≤ K*p` after clearing denominators
(`p * w = L`).  At most `K` light primes then give
`a * sum ws ≤ K^2 * L`, i.e. `sum 1/p ≤ K^2 / a`. -/
theorem light_charge_scaled {K a L : Nat} {ws : List Nat}
    (hlen : ws.length ≤ K)
    (hdelay : ∀ w ∈ ws, a * w ≤ K * L) :
    a * sumNat ws ≤ K ^ 2 * L := by
  rw [mul_sumNat]
  have h1 : sumNat (ws.map (fun w => a * w)) ≤ ws.length * (K * L) := by
    have h := sumNat_le_length_mul (ws.map (fun w => a * w)) (by
      intro y hy
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
      exact hdelay w hw)
    simpa [List.length_map] using h
  refine Nat.le_trans h1 ?_
  have h2 : ws.length * (K * L) ≤ K * (K * L) :=
    Nat.mul_le_mul_right _ hlen
  refine Nat.le_trans h2 ?_
  have : K ^ 2 * L = K * (K * L) := by
    rw [Nat.pow_two]
    ac_rfl
  omega

/-- Product budget: an owner `a` with `m` assigned primes, each of
delay at most `K` (`a ≤ K*p`), satisfies `a^m ≤ K^m * prod p`.
High multiplicity is therefore expensive in height, not free. -/
theorem pow_length_le {a K : Nat} :
    ∀ ps : List Nat, (∀ p ∈ ps, a ≤ K * p) →
      a ^ ps.length ≤ K ^ ps.length * prodNat ps
  | [], _ => by simp [prodNat]
  | p :: ps, h => by
      have hp : a ≤ K * p := h p (by simp)
      have ih : a ^ ps.length ≤ K ^ ps.length * prodNat ps :=
        pow_length_le ps
          (fun q hq => h q (List.mem_cons_of_mem p hq))
      have hmul : a ^ ps.length * a ≤
          (K ^ ps.length * prodNat ps) * (K * p) :=
        Nat.mul_le_mul ih hp
      simp only [List.length_cons, prodNat, Nat.pow_succ]
      have heq : K ^ ps.length * K * (p * prodNat ps) =
          (K ^ ps.length * prodNat ps) * (K * p) := by ac_rfl
      omega

/-- Product budget against the ambient height: distinct assigned
primes have `prod p ≤ n` (they divide a fixed nonzero integer of
size `n`, or are distinct primes below the cutoff), so
`a^m ≤ K^m * n`.  For `a > K` this bounds multiplicity `m`. -/
theorem pow_length_le_of_prod_le {a K n : Nat} {ps : List Nat}
    (hdelay : ∀ p ∈ ps, a ≤ K * p)
    (hprod : prodNat ps ≤ n) :
    a ^ ps.length ≤ K ^ ps.length * n :=
  Nat.le_trans (pow_length_le ps hdelay)
    (Nat.mul_le_mul_left _ hprod)

/-! ## Reservation, CRT cost, E2 delay -/

/-- Prime-owner uniqueness: selected marks are pairwise coprime,
so a prime dividing two selected marks must be `1`.  Reservation
is a genuine partition of primes among owners. -/
theorem eq_one_of_dvd_both_of_coprime {p a b : Nat}
    (hcop : Nat.Coprime a b) (ha : p ∣ a) (hb : p ∣ b) :
    p = 1 := by
  have h : p ∣ Nat.gcd a b := Nat.dvd_gcd ha hb
  rw [hcop] at h
  exact Nat.eq_one_of_dvd_one h

/-- Pairwise coprimality by position (duplicates excluded):
head coprime to every later entry, recursively. -/
def PairwiseCoprime : List Nat → Prop
  | [] => True
  | p :: ps => (∀ q ∈ ps, Nat.Coprime p q) ∧ PairwiseCoprime ps

theorem coprime_prodNat {p : Nat} :
    ∀ ps : List Nat, (∀ q ∈ ps, Nat.Coprime p q) →
      Nat.Coprime p (prodNat ps)
  | [], _ => by simp [prodNat, Nat.Coprime]
  | q :: qs, h => by
      have hpq : Nat.Coprime p q := h q (by simp)
      have ih : Nat.Coprime p (prodNat qs) :=
        coprime_prodNat qs
          (fun r hr => h r (List.mem_cons_of_mem q hr))
      simpa [prodNat] using hpq.mul_right ih

/-- CRT activation cost: pairwise-coprime divisors of `n` have
product dividing `n`.  Activating many owners by CRT is paid for
in modulus height — the owner-1 tradeoff of PR #50, exact form. -/
theorem prodNat_dvd_of_pairwise_coprime {n : Nat} :
    ∀ ps : List Nat,
      (∀ p ∈ ps, p ∣ n) → PairwiseCoprime ps →
      prodNat ps ∣ n
  | [], _, _ => by simp [prodNat]
  | p :: ps, hdvd, hcop => by
      have hp : p ∣ n := hdvd p (by simp)
      have htail : prodNat ps ∣ n :=
        prodNat_dvd_of_pairwise_coprime ps
          (fun q hq => hdvd q (List.mem_cons_of_mem p hq)) hcop.2
      have hcop_prod : Nat.Coprime p (prodNat ps) :=
        coprime_prodNat ps hcop.1
      simpa [prodNat] using
        hcop_prod.mul_dvd_of_dvd_of_dvd hp htail

/-- CRT cost in height form: product of activated pairwise-coprime
divisors is at most `n` itself. -/
theorem prodNat_le_of_pairwise_coprime {n : Nat} (hn : 0 < n)
    {ps : List Nat} (hdvd : ∀ p ∈ ps, p ∣ n)
    (hcop : PairwiseCoprime ps) :
    prodNat ps ≤ n :=
  Nat.le_of_dvd hn (prodNat_dvd_of_pairwise_coprime ps hdvd hcop)

/-- E2 delay, reuse bound: a prime dividing two cofactor hits
`M - s` and `M - t` with `s < t ≤ M` is at most the separation
`t - s`.  One early prime cannot cover two far-apart delayed
hits; covering a long consecutive cofactor run needs many
distinct early primes or small ones. -/
theorem le_sub_of_dvd_cofactors {q M s t : Nat}
    (hst : s < t) (ht : t ≤ M)
    (hs : q ∣ M - s) (ht' : q ∣ M - t) :
    q ≤ t - s := by
  have hdiff : q ∣ (M - s) - (M - t) := Nat.dvd_sub hs ht'
  have heq : (M - s) - (M - t) = t - s := by omega
  rw [heq] at hdiff
  exact Nat.le_of_dvd (by omega) hdiff

/-! ## Sieve double counting and APR composition -/

/-- Finite Fubini: sieve double sums swap.  Charge
`sum_ell sum_{a in R, ell | n-a} 1/a` equals
`sum_a m(a)/a` at any common scale; this is the exact interface
between per-prime AP charge (APR) and per-offset multiplicity
(Bonferroni). -/
theorem sumNat_sumNat_comm {α β : Type} (f : α → β → Nat) :
    ∀ (xs : List α) (ys : List β),
      sumNat (xs.map (fun x => sumNat (ys.map (f x)))) =
        sumNat (ys.map (fun y => sumNat (xs.map (fun x => f x y))))
  | [], ys => by
      simp only [List.map_nil, sumNat]
      exact (sumNat_map_zero ys).symm
  | x :: xs, ys => by
      have ih := sumNat_sumNat_comm f xs ys
      simp only [List.map_cons, sumNat]
      rw [ih, ← sumNat_map_add (f x)
        (fun y => sumNat (xs.map (fun x => f x y))) ys]

/-- APR dyadic composition: per-block accepted mass `A_j` with
`c ≤ j * A_j` (scaled `A_j ≥ c/j`) over a dyadic group of blocks
with `j ≤ M` gives `length * c ≤ M * sum A_j`.  With
`M = 2^(k+1)` and `length = 2^k` each dyadic group contributes a
constant; summing groups is the `log J` divergence shape.
Blocks are `(j, A_j)` pairs. -/
theorem apr_dyadic_group {c M : Nat} :
    ∀ blocks : List (Nat × Nat),
      (∀ b ∈ blocks, b.1 ≤ M) →
      (∀ b ∈ blocks, c ≤ b.1 * b.2) →
      blocks.length * c ≤ M * sumNat (blocks.map Prod.snd)
  | [], _, _ => by simp [sumNat]
  | b :: bs, hj, hA => by
      have hb1 : b.1 ≤ M := hj b (by simp)
      have hb2 : c ≤ b.1 * b.2 := hA b (by simp)
      have ih : bs.length * c ≤ M * sumNat (bs.map Prod.snd) :=
        apr_dyadic_group bs
          (fun x hx => hj x (List.mem_cons_of_mem b hx))
          (fun x hx => hA x (List.mem_cons_of_mem b hx))
      have hmono : b.1 * b.2 ≤ M * b.2 :=
        Nat.mul_le_mul_right _ hb1
      simp only [List.length_cons, List.map_cons, sumNat,
        Nat.succ_mul, Nat.mul_add]
      omega

/-- Excess/APR collision algebra, scaled: prime mass at least `L`,
transfer `primeMass ≤ T * M + excess`, excess at most `E` force
`L ≤ T * M + E`.  Bounded `M` and small excess cannot coexist
with divergent prime mass — the exact quantifier shape of the
middle-band wall. -/
theorem collision {L primeMass T M excess E : Nat}
    (hL : L ≤ primeMass)
    (htransfer : primeMass ≤ T * M + excess)
    (hE : excess ≤ E) :
    L ≤ T * M + E := by omega

/-- Contrapositive face: if `T * M + E < L` then excess exceeds
`E` or prime mass is below `L` — a bounded-middle construction
must pay in excess, i.e. in heavy-delay or high-multiplicity
owners. -/
theorem excess_or_primeMass_lt {L primeMass T M excess E : Nat}
    (htransfer : primeMass ≤ T * M + excess)
    (h : T * M + E < L) :
    E < excess ∨ primeMass < L := by omega

/-! ## Controls: positive, falsifier, boundary -/

-- Positive: light charge instance, K=2, a=6, weights for p=3,5 at
-- L=15 are 5,3; a*w = 30,18 ≤ K*L = 30; a*sum = 48 ≤ 4*15 = 60.
example : 6 * sumNat [5, 3] ≤ 2 ^ 2 * 15 :=
  light_charge_scaled (K := 2) (a := 6) (L := 15) (ws := [5, 3])
    (by decide) (by decide)

-- Falsifier: constant-1 transfer fails at one owner (Y=13,
-- a=29, p=19): scaled by 551 = 19*29, H=29, allowance=19,
-- excess=10 > 0.  The excess lemma cannot use T=1.
example : ({ light := 0, heavy := 29, allowance := 19 } :
    OwnerMass).excess = 10 := by decide

-- Boundary: light exactly at allowance contributes zero excess;
-- one unit over contributes exactly one.
example : ({ light := 19, heavy := 0, allowance := 19 } :
    OwnerMass).excess = 0 := by decide
example : ({ light := 20, heavy := 0, allowance := 19 } :
    OwnerMass).excess = 1 := by decide

-- Product budget boundary: a=49=7*7, K=7, ps=[7,7]:
-- 49^2 ≤ 7^2 * 49 with equality of the delay bound a = K*p.
example : 49 ^ [7, 7].length ≤ 7 ^ [7, 7].length * prodNat [7, 7] :=
  pow_length_le [7, 7] (by decide)

-- Histogram Markov boundary: values [3,3,3], t=2:
-- count 3, 3*(2+1)=9 = sum, sharp.
example : ([3, 3, 3].filter (fun x => 2 < x)).length * (2 + 1) ≤
    sumNat [3, 3, 3] :=
  count_gt_mul_le_sumNat 2 [3, 3, 3]

-- CRT cost positive control: 3,5,7 pairwise coprime divisors of
-- 105, product 105 ≤ 105 sharp.  Falsifier shape: duplicates
-- [3,3] are not PairwiseCoprime (gcd 3 3 = 3 ≠ 1), so the
-- product-divides conclusion is not available — as it must not
-- be, since 9 ∤ 105.
example : prodNat [3, 5, 7] ≤ 105 :=
  prodNat_le_of_pairwise_coprime (by decide) (by decide)
    ⟨by decide, by decide, by decide, trivial⟩
example : ¬ PairwiseCoprime [3, 3] := by
  intro h
  have h33 : Nat.Coprime 3 3 := h.1 3 (by simp)
  exact (by decide : ¬ Nat.gcd 3 3 = 1) h33

-- E2 reuse boundary: q=3 divides 20-2=18 and 20-5=15,
-- separation 3, q = separation sharp; q=5 cannot divide both.
example : 3 ≤ 5 - 2 :=
  le_sub_of_dvd_cofactors (q := 3) (M := 20) (s := 2) (t := 5)
    (by decide) (by decide) (by decide) (by decide)

-- Fubini control on a 2x3 charge table.
example : sumNat ([1, 2].map (fun x =>
      sumNat ([10, 20, 30].map (fun y => x * y)))) =
    sumNat ([10, 20, 30].map (fun y =>
      sumNat ([1, 2].map (fun x => x * y)))) :=
  sumNat_sumNat_comm (fun x y => x * y) [1, 2] [10, 20, 30]

-- APR dyadic control: blocks j=2,3,4 with A=3,2,2, c=6, M=4:
-- 3*6=18 ≤ 4*(3+2+2)=28.
example : [(2, 3), (3, 2), (4, 2)].length * 6 ≤
    4 * sumNat ([(2, 3), (3, 2), (4, 2)].map Prod.snd) :=
  apr_dyadic_group [(2, 3), (3, 2), (4, 2)] (by decide) (by decide)

#print axioms sumNat_le_length_mul
#print axioms sumNat_filter_add
#print axioms count_gt_mul_le_sumNat
#print axioms sum_total_le
#print axioms sum_excess_le
#print axioms sum_excess_le_heavy_of_light_le
#print axioms light_charge_scaled
#print axioms pow_length_le
#print axioms pow_length_le_of_prod_le
#print axioms eq_one_of_dvd_both_of_coprime
#print axioms prodNat_dvd_of_pairwise_coprime
#print axioms prodNat_le_of_pairwise_coprime
#print axioms le_sub_of_dvd_cofactors
#print axioms sumNat_sumNat_comm
#print axioms apr_dyadic_group
#print axioms collision
#print axioms excess_or_primeMass_lt

end OwnerExcessSieve460
