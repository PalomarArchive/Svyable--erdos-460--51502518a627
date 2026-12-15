import Init

set_option autoImplicit false
set_option warningAsError true

namespace Erdos460.MiddleCapacity

private theorem coprime_prod (q : Nat) (ps : List Nat)
    (hc : ∀ p ∈ ps, Nat.Coprime q p) : Nat.Coprime q ps.prod := by
  induction ps with
  | nil => exact Nat.coprime_one_right q
  | cons p ps ih =>
    rw [List.prod_cons]
    exact (hc p (by simp)).mul_right (ih (fun x hx => hc x (by simp [hx])))

private theorem prod_dvd (ps : List Nat) (m : Nat)
    (hc : ps.Pairwise Nat.Coprime)
    (hd : ∀ p ∈ ps, p ∣ m) : ps.prod ∣ m := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.pairwise_cons] at hc
    rw [List.prod_cons]
    exact (coprime_prod p ps hc.1).mul_dvd_of_dvd_of_dvd
      (hd p (by simp)) (ih hc.2 (fun x hx => hd x (by simp [hx])))

private theorem power_le_prod (s : Nat) (ps : List Nat)
    (h : ∀ p ∈ ps, s ≤ p) : s ^ ps.length ≤ ps.prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.length_cons, Nat.pow_succ, List.prod_cons, Nat.mul_comm p]
    exact Nat.mul_le_mul (ih (fun x hx => h x (by simp [hx]))) (h p (by simp))

/-- Removing the actual blocking prime from a rejected mark leaves the
entire product of distinct delayed primes dividing its cofactor. -/
theorem cofactor_product_dvd {q m : Nat} (ps : List Nat)
    (hq : q ∣ m) (hc : ps.Pairwise Nat.Coprime)
    (hqc : ∀ p ∈ ps, Nat.Coprime q p)
    (hd : ∀ p ∈ ps, p ∣ m) : ps.prod ∣ m / q := by
  apply (Nat.dvd_div_iff_mul_dvd hq).mpr
  exact (coprime_prod q ps hqc).mul_dvd_of_dvd_of_dvd hq (prod_dvd ps m hc hd)

/-- A rejected offset cannot explain arbitrarily many large acquisitions:
the complete product, not merely a single largest prime, consumes height. -/
theorem cofactor_power_budget {q m s : Nat} (ps : List Nat)
    (_hq0 : 0 < q) (hm : 0 < m) (hq : q ∣ m)
    (hc : ps.Pairwise Nat.Coprime) (hqc : ∀ p ∈ ps, Nat.Coprime q p)
    (hd : ∀ p ∈ ps, p ∣ m) (hs : ∀ p ∈ ps, s ≤ p) :
    s ^ ps.length ≤ m / q := by
  have hm' : 0 < m / q := by
    apply Nat.pos_of_ne_zero
    intro hz
    have he := Nat.div_mul_cancel hq
    rw [hz, Nat.zero_mul] at he
    omega
  exact Nat.le_trans (power_le_prod s ps hs)
    (Nat.le_of_dvd hm' (cofactor_product_dvd ps hq hc hqc hd))

/-- Every later odd hit of a blocker q owned at b occupies exactly one
positive slot k in its progression. This is exact, not a density bound. -/
theorem blocker_slot {n b d q D : Nat}
    (hq : 0 < q) (hc : Nat.Coprime 2 q) (hbd : b < d)
    (hdD : d ≤ D) (hDn : D < n)
    (hbodd : b % 2 = 1) (hdodd : d % 2 = 1)
    (hqb : q ∣ n-b) (hqd : q ∣ n-d) :
    ∃ k, 0 < k ∧ k ≤ (D-b)/(2*q) ∧ d = b+2*q*k := by
  have he : n-b-(n-d)=d-b := by omega
  have hgap : q ∣ d-b := he ▸ Nat.dvd_sub hqb hqd
  have heven : 2 ∣ d-b := Nat.dvd_of_mod_eq_zero (by omega)
  obtain ⟨k,hk⟩ := hc.mul_dvd_of_dvd_of_dvd heven hgap
  have hk0 : 0 < k := by
    by_cases hz : k = 0
    · rw [hz, Nat.mul_zero] at hk
      omega
    · omega
  refine ⟨k,hk0,?_,by omega⟩
  apply (Nat.le_div_iff_mul_le (by omega : 0 < 2*q)).mpr
  rw [Nat.mul_comm k, ← hk]
  omega

/-- The exact quotient in slot k is m-2k, where n-b=q*m. -/
theorem slot_cofactor {n b q m k : Nat}
    (hq : 0 < q) (h : n-b = q*m) :
    (n-(b+2*q*k))/q = m-2*k := by
  rw [← Nat.sub_sub, h]
  have he : 2*q*k = q*(2*k) := by
    rw [Nat.mul_comm 2 q, Nat.mul_assoc]
  rw [he, ← Nat.mul_sub_left_distrib, Nat.mul_div_cancel_left _ hq]

private theorem aggregate (s : Nat) (slots : List Nat) (P : Nat → List Nat)
    (c : Nat → Nat) (h : ∀ j ∈ slots, s ^ (P j).length ≤ c j) :
    s ^ ((slots.map (fun j => (P j).length)).sum) ≤ (slots.map c).prod := by
  induction slots with
  | nil => simp
  | cons j js ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons, Nat.pow_add]
    exact Nat.mul_le_mul (h j (by simp)) (ih (fun i hi => h i (by simp [hi])))

/-- Global reuse capacity of one blocker across ALL its odd-hit slots.
Rows may reuse delayed primes across slots; this counts every incidence.
The right side is an explicit falling product of reduced marks. -/
theorem global_reuse_capacity {n b q m s D : Nat}
    (hq : 0 < q) (hqm : n-b = q*m) (hD : D < n)
    (P : Nat → List Nat)
    (hc : ∀ k ∈ List.range' 1 ((D-b)/(2*q)), (P k).Pairwise Nat.Coprime)
    (hqc : ∀ k ∈ List.range' 1 ((D-b)/(2*q)), ∀ p ∈ P k, Nat.Coprime q p)
    (hd : ∀ k ∈ List.range' 1 ((D-b)/(2*q)), ∀ p ∈ P k, p ∣ n-(b+2*q*k))
    (hs : ∀ k ∈ List.range' 1 ((D-b)/(2*q)), ∀ p ∈ P k, s ≤ p) :
    s ^ (((List.range' 1 ((D-b)/(2*q))).map (fun k => (P k).length)).sum)
      ≤ ((List.range' 1 ((D-b)/(2*q))).map (fun k => m-2*k)).prod := by
  apply aggregate
  intro k hk
  obtain ⟨i,hi,hki⟩ := List.mem_range'.mp hk
  have hkbound : k ≤ (D-b)/(2*q) := by simp at hki; omega
  have hkpos : 0 < k := by simp at hki; omega
  have hmul := (Nat.le_div_iff_mul_le (by omega : 0 < 2*q)).mp hkbound
  rw [Nat.mul_comm k] at hmul
  have hprod : 0 < 2*q*k := Nat.mul_pos (by omega) hkpos
  have hmark : 0 < n-(b+2*q*k) := by omega
  have he : n-(b+2*q*k) = q*(m-2*k) := by
    rw [← Nat.sub_sub, hqm, Nat.mul_sub_left_distrib]
    have h : 2*q*k = q*(2*k) := by rw [Nat.mul_comm 2 q, Nat.mul_assoc]
    rw [h]
  have hqd : q ∣ n-(b+2*q*k) := by rw [he]; exact Nat.dvd_mul_right _ _
  have hb := cofactor_power_budget (P k) hq hmark hqd (hc k hk)
    (hqc k hk) (hd k hk) (hs k hk)
  rwa [slot_cofactor hq hqm] at hb

-- Distinct-hit forced reuse from PR #54, expressed in actual cofactor slots.
theorem reuse_slots_control :
    9699690-31 = 59*164401 ∧
    149 = 31+2*59*1 ∧ 1093 = 31+2*59*9 ∧
    79 ∣ 164401-2*1 ∧ 89 ∣ 164401-2*9 := by decide

/-- Convert a row's multiplicative height into an exact integer count.
The threshold s may be chosen separately for each scale. -/
theorem cofactor_count_cap {q m s R : Nat} (ps : List Nat)
    (hq : 0 < q) (hm : 0 < m) (hqd : q ∣ m)
    (hc : ps.Pairwise Nat.Coprime) (hqc : ∀ p ∈ ps, Nat.Coprime q p)
    (hd : ∀ p ∈ ps, p ∣ m) (hs : ∀ p ∈ ps, s ≤ p)
    (hs1 : 1 < s) (hR : m/q < s^(R+1)) : ps.length ≤ R := by
  have h := cofactor_power_budget ps hq hm hqd hc hqc hd hs
  by_cases hh : ps.length ≤ R
  · exact hh
  · have hp := Nat.pow_le_pow_right (by omega : 0 < s)
        (show R+1 ≤ ps.length by omega)
    exact False.elim (Nat.not_lt_of_ge (Nat.le_trans hp h) hR)

private theorem sum_lengths_le (slots : List Nat) (P : Nat → List Nat) (R : Nat)
    (h : ∀ k ∈ slots, (P k).length ≤ R) :
    (slots.map (fun k => (P k).length)).sum ≤ slots.length * R := by
  induction slots with
  | nil => simp
  | cons k ks ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    have hk := h k (by simp)
    have ht := ih (fun j hj => h j (by simp [hj]))
    omega

/-- For a blocker q, the total count of delayed-prime incidences at
all its odd hit slots is capped by the number of slots times the
height budget R. No cross-prime injectivity is assumed. -/
theorem global_reuse_count {n b q m s D R : Nat}
    (hq : 0 < q) (hqm : n-b = q*m) (hD : D < n)
    (hs1 : 1 < s) (hR : m < s^(R+1))
    (P : Nat → List Nat)
    (hc : ∀ k ∈ List.range' 1 ((D-b)/(2*q)), (P k).Pairwise Nat.Coprime)
    (hqc : ∀ k ∈ List.range' 1 ((D-b)/(2*q)), ∀ p ∈ P k, Nat.Coprime q p)
    (hd : ∀ k ∈ List.range' 1 ((D-b)/(2*q)), ∀ p ∈ P k, p ∣ n-(b+2*q*k))
    (hs : ∀ k ∈ List.range' 1 ((D-b)/(2*q)), ∀ p ∈ P k, s ≤ p) :
    (((List.range' 1 ((D-b)/(2*q))).map (fun k => (P k).length)).sum)
      ≤ ((D-b)/(2*q))*R := by
  have h : ∀ k ∈ List.range' 1 ((D-b)/(2*q)), (P k).length ≤ R := by
    intro k hk
    obtain ⟨i,hi,hki⟩ := List.mem_range'.mp hk
    have hkbound : k ≤ (D-b)/(2*q) := by simp at hki; omega
    have hkpos : 0 < k := by simp at hki; omega
    have hmul := (Nat.le_div_iff_mul_le (by omega : 0 < 2*q)).mp hkbound
    rw [Nat.mul_comm k] at hmul
    have hprod : 0 < 2*q*k := Nat.mul_pos (by omega) hkpos
    have hmark : 0 < n-(b+2*q*k) := by omega
    have he : n-(b+2*q*k) = q*(m-2*k) := by
      rw [← Nat.sub_sub, hqm, Nat.mul_sub_left_distrib]
      have heq : 2*q*k = q*(2*k) := by rw [Nat.mul_comm 2 q, Nat.mul_assoc]
      rw [heq]
    have hqd : q ∣ n-(b+2*q*k) := by rw [he]; exact Nat.dvd_mul_right _ _
    apply cofactor_count_cap (P k) hq hmark hqd (hc k hk)
      (hqc k hk) (hd k hk) (hs k hk) hs1
    rw [slot_cofactor hq hqm]
    exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) hR
  simpa only [List.length_range'] using sum_lengths_le
    (List.range' 1 ((D-b)/(2*q))) P R h

-- Two forced delays at different slots are within the global capacity;
-- repeating a prime in the same row is not a valid pairwise hypothesis.
theorem repeated_prime_invalid : ¬ ([79,79] : List Nat).Pairwise Nat.Coprime := by decide

/-- A delay edge has much less height than the original mark:
all its delayed prime factors divide the HALF GAP, not just n-d. -/
theorem edge_product_dvd_half_gap {n d a : Nat} (ps : List Nat)
    (hda : d < a) (han : a ≤ n) (hodd : d % 2 = a % 2)
    (hc : ps.Pairwise Nat.Coprime)
    (h2 : ∀ p ∈ ps, Nat.Coprime 2 p)
    (hd : ∀ p ∈ ps, p ∣ n-d)
    (ha : ∀ p ∈ ps, p ∣ n-a) :
    ps.prod ∣ (a-d)/2 := by
  have he : n-d-(n-a) = a-d := by omega
  have hdiv : ∀ p ∈ ps, p ∣ a-d := by
    intro p hp
    exact he ▸ Nat.dvd_sub (hd p hp) (ha p hp)
  have heven : 2 ∣ a-d := Nat.dvd_of_mod_eq_zero (by omega)
  exact cofactor_product_dvd ps heven hc h2 hdiv

/-- Product-height loss is now measured in offset space, independent of n. -/
theorem edge_power_budget {n d a s : Nat} (ps : List Nat)
    (hda : d < a) (han : a ≤ n) (hodd : d % 2 = a % 2)
    (hc : ps.Pairwise Nat.Coprime)
    (h2 : ∀ p ∈ ps, Nat.Coprime 2 p)
    (hd : ∀ p ∈ ps, p ∣ n-d)
    (ha : ∀ p ∈ ps, p ∣ n-a)
    (hs : ∀ p ∈ ps, s ≤ p) :
    2 * s ^ ps.length ≤ a-d := by
  have hgap := edge_product_dvd_half_gap ps hda han hodd hc h2 hd ha
  have hpos : 0 < (a-d)/2 := by omega
  have hle := Nat.le_trans (power_le_prod s ps hs) (Nat.le_of_dvd hpos hgap)
  have ht := Nat.mul_le_mul_left 2 hle
  omega

/-- A two-hop dependency b -> d -> a spends both the blocker gap
and the product of all the delayed primes on the SAME edge d -> a. -/
theorem two_hop_edge_budget {n b d a q s : Nat} (ps : List Nat)
    (hb : b < d) (hda : d < a) (han : a ≤ n)
    (hbd : b % 2 = d % 2) (hdaodd : d % 2 = a % 2)
    (hq2 : Nat.Coprime 2 q) (hqb : q ∣ n-b) (hqd : q ∣ n-d)
    (hc : ps.Pairwise Nat.Coprime) (h2 : ∀ p ∈ ps, Nat.Coprime 2 p)
    (hd : ∀ p ∈ ps, p ∣ n-d) (ha : ∀ p ∈ ps, p ∣ n-a)
    (hs : ∀ p ∈ ps, s ≤ p) :
    2 * (q + s ^ ps.length) ≤ a-b := by
  have he : n-b-(n-d) = d-b := by omega
  have hqgap : q ∣ d-b := he ▸ Nat.dvd_sub hqb hqd
  have heven : 2 ∣ d-b := Nat.dvd_of_mod_eq_zero (by omega)
  have hfirst := Nat.le_of_dvd (Nat.sub_pos_of_lt hb)
    (hq2.mul_dvd_of_dvd_of_dvd heven hqgap)
  have hlast := edge_power_budget ps hda han hdaodd hc h2 hd ha hs
  omega

/-- Exact count bound at a given owner pair; no analytic/log assumptions.
In particular, two delayed primes >= s on the same edge require
a-b >= 2(q+s^2). -/
theorem two_hop_count_cap {n b d a q s R : Nat} (ps : List Nat)
    (hb : b < d) (hda : d < a) (han : a ≤ n)
    (hbd : b % 2 = d % 2) (hdaodd : d % 2 = a % 2)
    (hq2 : Nat.Coprime 2 q) (hqb : q ∣ n-b) (hqd : q ∣ n-d)
    (hc : ps.Pairwise Nat.Coprime) (h2 : ∀ p ∈ ps, Nat.Coprime 2 p)
    (hd : ∀ p ∈ ps, p ∣ n-d) (ha : ∀ p ∈ ps, p ∣ n-a)
    (hs : ∀ p ∈ ps, s ≤ p) (hs0 : 0 < s)
    (hR : a-b < 2*(q+s^(R+1))) :
    ps.length ≤ R := by
  have h := two_hop_edge_budget ps hb hda han hbd hdaodd hq2 hqb hqd hc h2 hd ha hs
  by_cases hh : ps.length ≤ R
  · exact hh
  · have hp := Nat.pow_le_pow_right hs0 (show R+1 ≤ ps.length by omega)
    omega

/-- All nonempty edge rows from b through blocker q to a have support
before (a-b-2s)/(2q). This is the exact support discount missing
from the global mark-height product. -/
theorem nonempty_edge_slot_support {n b a q s k : Nat} (ps : List Nat)
    (hq : 0 < q) (hk : 0 < k) (hda : b+2*q*k < a) (han : a ≤ n)
    (hodd : (b+2*q*k) % 2 = a % 2)
    (hc : ps.Pairwise Nat.Coprime) (h2 : ∀ p ∈ ps, Nat.Coprime 2 p)
    (hd : ∀ p ∈ ps, p ∣ n-(b+2*q*k)) (ha : ∀ p ∈ ps, p ∣ n-a)
    (hs : ∀ p ∈ ps, s ≤ p) (hs0 : 0 < s) (hps : 0 < ps.length) :
    k ≤ (a-b-2*s)/(2*q) := by
  have hg := edge_power_budget ps hda han hodd hc h2 hd ha hs
  have hp : s ≤ s^ps.length := by
    have h := Nat.pow_le_pow_right hs0 (show 1 ≤ ps.length by omega)
    simpa using h
  have hm : 0 < 2*q*k := Nat.mul_pos (by omega) hk
  apply (Nat.le_div_iff_mul_le (by omega : 0 < 2*q)).mpr
  rw [Nat.mul_comm k]
  omega

/-- Aggregate over a SINGLE ordered owner pair (b,a), all q-hit slots.
The product is of half-gaps to a, not of the large marks near n.
Each P k is a list of delayed primes owned at a. -/
theorem owner_pair_gap_product {n b a q s : Nat}
    (hq : 0 < q) (han : a ≤ n) (hodd : b % 2 = a % 2)
    (P : Nat → List Nat)
    (hc : ∀ k ∈ List.range' 1 ((a-b-1)/(2*q)), (P k).Pairwise Nat.Coprime)
    (h2 : ∀ k ∈ List.range' 1 ((a-b-1)/(2*q)), ∀ p ∈ P k, Nat.Coprime 2 p)
    (hd : ∀ k ∈ List.range' 1 ((a-b-1)/(2*q)), ∀ p ∈ P k, p ∣ n-(b+2*q*k))
    (ha : ∀ k ∈ List.range' 1 ((a-b-1)/(2*q)), ∀ p ∈ P k, p ∣ n-a)
    (hs : ∀ k ∈ List.range' 1 ((a-b-1)/(2*q)), ∀ p ∈ P k, s ≤ p) :
    s ^ (((List.range' 1 ((a-b-1)/(2*q))).map (fun k => (P k).length)).sum)
      ≤ ((List.range' 1 ((a-b-1)/(2*q))).map (fun k => (a-(b+2*q*k))/2)).prod := by
  apply aggregate
  intro k hk
  obtain ⟨i,hi,hki⟩ := List.mem_range'.mp hk
  have hkbound : k ≤ (a-b-1)/(2*q) := by simp at hki; omega
  have hkpos : 0 < k := by simp at hki; omega
  have hmul := (Nat.le_div_iff_mul_le (by omega : 0 < 2*q)).mp hkbound
  rw [Nat.mul_comm k] at hmul
  have hprod : 0 < 2*q*k := Nat.mul_pos (by omega) hkpos
  have hda : b+2*q*k < a := by omega
  have hpar : (b+2*q*k) % 2 = a % 2 := by
    have he : 2*q*k = 2*(q*k) := by rw [Nat.mul_assoc]
    rw [he]
    omega
  have hb := edge_power_budget (P k) hda han hpar (hc k hk)
    (h2 k hk) (hd k hk) (ha k hk) (hs k hk)
  omega

/-- Exact arithmetic for an edge of multiplicity two. This is an
arithmetic control, not a claim that these offsets form a greedy scan. -/
theorem edge_budget_control :
    ([3,5] : List Nat).prod ∣ (35-5)/2 ∧ 2*(7+3^2) ≤ 35 := by decide

/-- A fixed delayed prime can only recur in blocker q's slot column
at a separation divisible by p. This is the exact CRT spacing in
the cofactor coordinate, after removing the blocker q. -/
theorem cofactor_column_spacing {m p k l : Nat}
    (hkl : k < l) (hml : 2*l ≤ m) (hc : Nat.Coprime p 2)
    (hk : p ∣ m-2*k) (hl : p ∣ m-2*l) :
    p ∣ l-k := by
  have he : m-2*k-(m-2*l) = 2*(l-k) := by omega
  have h := Nat.dvd_sub hk hl
  rw [he] at h
  exact hc.dvd_of_dvd_mul_left h

/-- Distinct actual slots in [1,K] for one p occupy distinct quotient
buckets of length p, giving floor((K-1)/p)+1 rather than K.
This is valid for ANY sublist of cofactor hits. -/
theorem cofactor_column_count {m p K : Nat} (slots : List Nat)
    (hp : 0 < p) (hc : Nat.Coprime p 2) (hnd : slots.Nodup)
    (hr : ∀ k ∈ slots, 1 ≤ k ∧ k ≤ K ∧ 2*k ≤ m)
    (hd : ∀ k ∈ slots, p ∣ m-2*k) :
    slots.length ≤ (K-1)/p+1 := by
  have inj : ∀ k ∈ slots, ∀ l ∈ slots,
      (k-1)/p = (l-1)/p → k = l := by
    have step : ∀ k ∈ slots, ∀ l ∈ slots, k < l →
        (k-1)/p = (l-1)/p → False := by
      intro k hk l hl hkl he
      have hgap := Nat.le_of_dvd (Nat.sub_pos_of_lt hkl)
        (cofactor_column_spacing hkl (hr l hl).2.2 hc (hd k hk) (hd l hl))
      have hk1 := (hr k hk).1
      have hl1 := (hr l hl).1
      have h1 := Nat.div_add_mod (k-1) p
      have h2 := Nat.div_add_mod (l-1) p
      rw [he] at h1
      have h3 := Nat.mod_lt (k-1) hp
      have h4 := Nat.mod_lt (l-1) hp
      omega
    intro k hk l hl he
    by_cases h : k = l
    · exact h
    · rcases Nat.lt_or_gt_of_ne h with hlt | hgt
      · exact False.elim (step k hk l hl hlt he)
      · exact False.elim (step l hl k hk hgt he.symm)
  have mapnd : ∀ t : List Nat, t.Nodup → (∀ k ∈ t, k ∈ slots) →
      (t.map (fun k => (k-1)/p)).Nodup := by
    intro t
    induction t with
    | nil => simp
    | cons k t ih =>
      intro hn hsub
      rw [List.nodup_cons] at hn
      rw [List.map_cons, List.nodup_cons]
      constructor
      · intro hm
        obtain ⟨l,hl,he⟩ := List.mem_map.mp hm
        have hkl := inj l (hsub l (by simp [hl])) k (hsub k (by simp)) he
        exact hn.1 (hkl ▸ hl)
      · exact ih hn.2 (fun l hl => hsub l (by simp [hl]))
  have hsub : slots.map (fun k => (k-1)/p) ⊆ List.range ((K-1)/p+1) := by
    intro j hj
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hj
    have h := Nat.div_le_div_right (show k-1 ≤ K-1 by have := (hr k hk).2.1; omega)
      (c := p)
    exact List.mem_range.mpr (by omega)
  have h := (mapnd slots hnd (fun _ hk => hk)).length_le_of_subset hsub
  simpa using h

/-- The two-prime collision matrix is column-simple for p≥K.
This does not falsely assert that the blocker is globally injective. -/
theorem cofactor_large_column_simple {m p K : Nat} (slots : List Nat)
    (hp : 0 < p) (hc : Nat.Coprime p 2) (hnd : slots.Nodup)
    (hK : K ≤ p)
    (hr : ∀ k ∈ slots, 1 ≤ k ∧ k ≤ K ∧ 2*k ≤ m)
    (hd : ∀ k ∈ slots, p ∣ m-2*k) :
    slots.length ≤ 1 := by
  have h := cofactor_column_count slots hp hc hnd hr hd
  have hlt : K-1 < p := by omega
  rw [Nat.div_eq_of_lt hlt, Nat.zero_add] at h
  exact h

/-- Sharp two-hop inequality using the actual prime product, rather
than a uniform lower threshold for all prime factors. -/
theorem two_hop_product_budget {n b d a q : Nat} (ps : List Nat)
    (hb : b < d) (hda : d < a) (han : a ≤ n)
    (hbd : b % 2 = d % 2) (hdaodd : d % 2 = a % 2)
    (hq2 : Nat.Coprime 2 q) (hqb : q ∣ n-b) (hqd : q ∣ n-d)
    (hc : ps.Pairwise Nat.Coprime) (h2 : ∀ p ∈ ps, Nat.Coprime 2 p)
    (hd : ∀ p ∈ ps, p ∣ n-d) (ha : ∀ p ∈ ps, p ∣ n-a) :
    2 * (q + ps.prod) ≤ a-b := by
  have he : n-b-(n-d) = d-b := by omega
  have hqgap : q ∣ d-b := he ▸ Nat.dvd_sub hqb hqd
  have heven : 2 ∣ d-b := Nat.dvd_of_mod_eq_zero (by omega)
  have hfirst := Nat.le_of_dvd (Nat.sub_pos_of_lt hb)
    (hq2.mul_dvd_of_dvd_of_dvd heven hqgap)
  have hgap := edge_product_dvd_half_gap ps hda han hdaodd hc h2 hd ha
  have hpos : 0 < (a-d)/2 := by omega
  have hlast := Nat.le_of_dvd hpos hgap
  omega

/-- Sharpness control in arithmetic (not asserted to be a greedy trace):
n=122, b=3, d=17, a=47, q=7, p=3,5. Both selected marks are
coprime to each other and the anchor; both gaps meet their lower bounds. -/
theorem two_hop_sharp_control :
    Nat.Coprime (122-3) (122-47) ∧ Nat.Coprime 122 (122-3) ∧
    Nat.Coprime 122 (122-47) ∧ Nat.Coprime 122 (122-17) ∧
    7 ∣ 122-3 ∧ 7 ∣ 122-17 ∧
    ([3,5] : List Nat).prod ∣ 122-17 ∧
    ([3,5] : List Nat).prod ∣ 122-47 ∧
    2*(7+([3,5] : List Nat).prod) = 47-3 := by decide

end Erdos460.MiddleCapacity

#print axioms Erdos460.MiddleCapacity.cofactor_product_dvd
#print axioms Erdos460.MiddleCapacity.cofactor_power_budget
#print axioms Erdos460.MiddleCapacity.blocker_slot
#print axioms Erdos460.MiddleCapacity.slot_cofactor
#print axioms Erdos460.MiddleCapacity.global_reuse_capacity
#print axioms Erdos460.MiddleCapacity.reuse_slots_control

#print axioms Erdos460.MiddleCapacity.cofactor_count_cap
#print axioms Erdos460.MiddleCapacity.global_reuse_count
#print axioms Erdos460.MiddleCapacity.repeated_prime_invalid

#print axioms Erdos460.MiddleCapacity.edge_product_dvd_half_gap
#print axioms Erdos460.MiddleCapacity.edge_power_budget
#print axioms Erdos460.MiddleCapacity.two_hop_edge_budget
#print axioms Erdos460.MiddleCapacity.two_hop_count_cap
#print axioms Erdos460.MiddleCapacity.nonempty_edge_slot_support
#print axioms Erdos460.MiddleCapacity.owner_pair_gap_product
#print axioms Erdos460.MiddleCapacity.edge_budget_control

#print axioms Erdos460.MiddleCapacity.cofactor_column_spacing
#print axioms Erdos460.MiddleCapacity.cofactor_column_count
#print axioms Erdos460.MiddleCapacity.cofactor_large_column_simple

#print axioms Erdos460.MiddleCapacity.two_hop_product_budget
#print axioms Erdos460.MiddleCapacity.two_hop_sharp_control
