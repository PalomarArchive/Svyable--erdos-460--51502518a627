import AcquisitionFixedPoint

set_option warningAsError true

namespace Erdos460.Acquisition.CRTCover

/-- Selected offsets may never share a prime coordinate at the endpoint.
Only primes up to D can occur in a collision within the strict prefix. -/
def Safe (D : Nat) (B : Nat → Prop) (r : Nat → Nat) : Prop :=
  ∀ p, Prime p → p ≤ D → ∀ a b, a < b → b ≤ D → B a → B b →
    ¬ (a % p = r p ∧ b % p = r p)

/-- Every missing offset must have an actual EARLIER selected witness.
The chosen prime need not be the least prime factor. -/
def Covers (D : Nat) (B : Nat → Prop) (r : Nat → Nat) : Prop :=
  ∀ d, d ≤ D → ¬ B d → ∃ a p, a < d ∧ B a ∧ Prime p ∧ p ≤ D ∧
    a % p = r p ∧ d % p = r p

/-- A subcollection of coordinates suffices to cover every rejected row. -/
def LockedCover (D : Nat) (B P : Nat → Prop) (r : Nat → Nat) : Prop :=
  ∀ d, d ≤ D → ¬ B d → ∃ a p, a < d ∧ B a ∧ Prime p ∧ p ≤ D ∧
    P p ∧ a % p = r p ∧ d % p = r p

theorem dvd_sub_iff_residue {n d p : Nat} (hd : d ≤ n) :
    p ∣ n-d ↔ d % p = n % p := by
  constructor
  · intro h
    have hz := Nat.mod_eq_zero_of_dvd h
    have he : n = (n-d)+d := (Nat.sub_add_cancel hd).symm
    calc
      d % p = ((n-d)+d) % p := by
        rw [Nat.add_mod, hz, Nat.zero_add, Nat.mod_mod]
      _ = n % p := by rw [← he]
  · intro h
    exact Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq h.symm)

/-- A common prime of two strict prefix marks is at most their gap. -/
theorem common_prime_le_gap {n a b p : Nat} (hab : a < b) (hbn : b < n)
    (hpa : p ∣ n-a) (hpb : p ∣ n-b) : p ≤ b-a := by
  have hg := Nat.dvd_sub hpa hpb
  rw [show n-a-(n-b) = b-a by omega] at hg
  exact Nat.le_of_dvd (by omega) hg

/-- Exact characterization: every allowed endpoint residue vector has
the designated greedy prefix iff it is collision-safe and covers all
rejections chronologically. The statement uses the repository's actual
anchored strict Greedy, not a surrogate independent-set model. -/
theorem prefix_iff_mask {n D : Nat} {S B : Nat → Prop}
    (hG : Greedy n S) (hD : D < n) :
    (∀ d, d ≤ D → (B d ↔ S d)) ↔
      Safe D B (fun p => n % p) ∧ Covers D B (fun p => n % p) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro p hp _ a b hab hb ha hbb hh
      have hsA := (h a (by omega)).mp ha
      have hsB := (h b hb).mp hbb
      exact Nat.not_coprime_of_dvd_of_dvd hp.1
        ((dvd_sub_iff_residue (by omega : a ≤ n)).mpr hh.1)
        ((dvd_sub_iff_residue (by omega : b ≤ n)).mpr hh.2)
        (greedy_pairwise hG hsA hsB (by omega))
    · intro d hd hnB
      classical
      by_cases hcov : ∃ a p, a < d ∧ B a ∧ Prime p ∧ p ≤ D ∧
          a % p = n % p ∧ d % p = n % p
      · exact hcov
      · exfalso
        apply hnB
        apply (h d hd).mpr
        apply (hG d).mpr
        refine ⟨by omega, ?_⟩
        intro a ha hsA
        apply (coprime_iff_no_common_prime (by omega : 0 < n-d)).mpr
        intro p hp hpd hpa
        have hgap := common_prime_le_gap ha (by omega : d < n) hpa hpd
        exact hcov ⟨a,p,ha,(h a (by omega)).mpr hsA,hp,by omega,
          (dvd_sub_iff_residue (by omega : a ≤ n)).mp hpa,
          (dvd_sub_iff_residue (by omega : d ≤ n)).mp hpd⟩
  · rintro ⟨hsafe,hcover⟩ d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro hd
      constructor
      · intro hb
        apply (hG d).mpr
        refine ⟨by omega, ?_⟩
        intro a ha hsA
        have hba := (ih a ha (by omega)).mpr hsA
        apply (coprime_iff_no_common_prime (by omega : 0 < n-d)).mpr
        intro p hp hpd hpa
        have hgap := common_prime_le_gap ha (by omega : d < n) hpa hpd
        exact hsafe p hp (by omega) a d ha hd hba hb
          ⟨(dvd_sub_iff_residue (by omega : a ≤ n)).mp hpa,
           (dvd_sub_iff_residue (by omega : d ≤ n)).mp hpd⟩
      · intro hs
        by_cases hb : B d
        · exact hb
        · obtain ⟨a,p,ha,hba,hp,_,hra,hrd⟩ := hcover d hd hb
          have hsA := (ih a ha (by omega)).mp hba
          exact False.elim (Nat.not_coprime_of_dvd_of_dvd hp.1
            ((dvd_sub_iff_residue (by omega : d ≤ n)).mpr hrd)
            ((dvd_sub_iff_residue (by omega : a ≤ n)).mpr hra)
            (((hG d).mp hs).2 a ha hsA))

/-- A witness cover defines an entire residue BOX. Unlocked coordinates
may vary independently subject only to avoiding selected-pair collisions. -/
theorem locked_box_replay {n D : Nat} {S B P : Nat → Prop}
    {r : Nat → Nat} (hG : Greedy n S) (hD : D < n)
    (hsafe : Safe D B (fun p => n % p))
    (hcover : LockedCover D B P r)
    (hlock : ∀ p, P p → r p = n % p) :
    ∀ d, d ≤ D → (B d ↔ S d) := by
  apply (prefix_iff_mask hG hD).mpr
  refine ⟨hsafe, ?_⟩
  intro d hd hb
  obtain ⟨a,p,ha,hba,hp,hpD,hpP,hra,hrd⟩ := hcover d hd hb
  exact ⟨a,p,ha,hba,hp,hpD,hra.trans (hlock p hpP),hrd.trans (hlock p hpP)⟩

/-- For any actual cover one may release a coordinate if the other
coordinates still cover all rejections. No monotonicity in acceptance
is claimed for releasing a needed witness. -/
theorem release_coordinate {n D q : Nat} {S B : Nat → Prop}
    {r : Nat → Nat} (hG : Greedy n S) (hD : D < n)
    (hsafe : Safe D B (fun p => n % p))
    (hcover : LockedCover D B (fun p => p ≠ q) r)
    (hlock : ∀ p, p ≠ q → r p = n % p) :
    ∀ d, d ≤ D → (B d ↔ S d) :=
  locked_box_replay hG hD hsafe hcover hlock

/-- A common-denominator natural weight, with the anchor excluded.
For harmonic weights use any common denominator for 1,...,D. -/
noncomputable def prefixCost (B : Nat → Prop) (w : Nat → Nat) : Nat → Nat :=
  by
    classical
    exact fun D => Nat.rec 0 (fun d s => s + if B (d+1) then w (d+1) else 0) D

theorem prefixCost_congr {B S : Nat → Prop} (w : Nat → Nat) :
    ∀ D, (∀ d, d ≤ D → (B d ↔ S d)) → prefixCost B w D = prefixCost S w D
  | 0, _ => rfl
  | D+1, h => by
    classical
    have he := prefixCost_congr w D (fun d hd => h d (by omega))
    have hp := propext (h (D+1) (by omega))
    change prefixCost B w D + (if B (D+1) then w (D+1) else 0) =
      prefixCost S w D + (if S (D+1) then w (D+1) else 0)
    rw [he, hp]

/-- Exact same-endpoint cost feasibility, with no probability/density step. -/
theorem low_cost_iff_mask {n D C : Nat} {S : Nat → Prop}
    (w : Nat → Nat) (hG : Greedy n S) (hD : D < n) :
    prefixCost S w D ≤ C ↔
      ∃ B : Nat → Prop, prefixCost B w D ≤ C ∧
        Safe D B (fun p => n % p) ∧ Covers D B (fun p => n % p) := by
  constructor
  · intro hc
    exact ⟨S,hc,(prefix_iff_mask hG hD).mp (fun _ _ => Iff.rfl)⟩
  · rintro ⟨B,hc,hsafe,hcover⟩
    have he := prefixCost_congr w D ((prefix_iff_mask hG hD).mpr ⟨hsafe,hcover⟩)
    rwa [he] at hc

/-- D = floor sqrt(n-1) is precisely this shell; strict boundary retained.
The shell mask is exact for the anchored greedy prefix, not the full tail. -/
theorem shell_low_cost_iff (D C : Nat) (w : Nat → Nat) :
    (∃ n, D*D+1 ≤ n ∧ n ≤ (D+1)*(D+1) ∧ D < n ∧
      prefixCost (selected n) w D ≤ C) ↔
    (∃ n, ∃ B : Nat → Prop, D*D+1 ≤ n ∧ n ≤ (D+1)*(D+1) ∧ D < n ∧
      prefixCost B w D ≤ C ∧ Safe D B (fun p => n % p) ∧
      Covers D B (fun p => n % p)) := by
  constructor
  · rintro ⟨n,hlo,hhi,hD,hc⟩
    obtain ⟨B,hB,hs,hc'⟩ := (low_cost_iff_mask w (selected_greedy n) hD).mp hc
    exact ⟨n,B,hlo,hhi,hD,hB,hs,hc'⟩
  · rintro ⟨n,B,hlo,hhi,hD,hB,hs,hc⟩
    exact ⟨n,hlo,hhi,hD,(low_cost_iff_mask w (selected_greedy n) hD).mpr
      ⟨B,hB,hs,hc⟩⟩

private theorem prime_two : Prime 2 := by
  refine ⟨by decide, ?_⟩
  intro d hd
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
  have hpos : d ≠ 0 := by
    intro he
    subst d
    simp at hd
  omega

/-- With B={0,1}, no coordinate creates a selected-pair collision. -/
theorem small_safe (n : Nat) : Safe 2 (fun d => d = 0 ∨ d = 1) (fun p => n % p) := by
  intro p hp hpD a b hab _ hA hB h
  have hp2 : p = 2 := by have := hp.1; omega
  have ha : a = 0 := by omega
  have hb : b = 1 := by omega
  subst p
  subst a
  subst b
  have he := h.1.trans h.2.symm
  omega

/-- Positive control: the even endpoint has the required rejection. -/
theorem even_control : Covers 2 (fun d => d = 0 ∨ d = 1) (fun p => 4 % p) := by
  intro d hd hb
  have he : d = 2 := by omega
  subst d
  exact ⟨0,2,by decide,Or.inl rfl,prime_two,by decide,by decide,by decide⟩

/-- Falsifier: safety alone does not imply replay. At n=3, offset 2
is the unit mark, so the prefix {0,1} cannot be the entire history. -/
theorem odd_control : ¬ Covers 2 (fun d => d = 0 ∨ d = 1) (fun p => 3 % p) := by
  intro h
  obtain ⟨a,p,_,_,hp,hpD,_,hr⟩ := h 2 (by decide) (by decide)
  have hp2 : p = 2 := by have := hp.1; omega
  subst p
  exact (by decide : (2 : Nat) % 2 ≠ 3 % 2) hr

theorem genuine_perturbation :
    ¬ selected 4 2 ∧ selected 3 2 := by
  have h4 := (prefix_iff_mask (selected_greedy 4) (by decide : 2 < 4)).mpr
    ⟨small_safe 4,even_control⟩
  constructor
  · intro hs
    have h := (h4 2 (by decide)).mpr hs
    omega
  · apply (selected_greedy 3 2).mpr
    refine ⟨by decide, ?_⟩
    intro a ha _
    have he : a = 0 ∨ a = 1 := by omega
    rcases he with rfl | rfl <;> decide

/-- Empty positive prefix: the anchor remains present and has zero cost. -/
theorem zero_boundary (n : Nat) (hn : 0 < n) (w : Nat → Nat) :
    (∀ d, d ≤ 0 → (d = 0 ↔ selected n d)) ∧ prefixCost (selected n) w 0 = 0 := by
  refine ⟨?_,rfl⟩
  intro d hd
  have he : d = 0 := by omega
  subst d
  exact ⟨fun _ => greedy_zero (selected_greedy n) hn, fun _ => rfl⟩

#print axioms dvd_sub_iff_residue
#print axioms common_prime_le_gap
#print axioms prefix_iff_mask
#print axioms locked_box_replay
#print axioms release_coordinate
#print axioms prefixCost_congr
#print axioms low_cost_iff_mask
#print axioms shell_low_cost_iff
#print axioms small_safe
#print axioms even_control
#print axioms odd_control
#print axioms genuine_perturbation
#print axioms zero_boundary

/-- The actual rational reciprocal prefix, with no scaling convention. -/
theorem harmonic_prefix_congr {B S : Nat → Prop} (D : Nat)
    (h : ∀ d, d ≤ D → (B d ↔ S d)) :
    greedyCost (D+1) B = greedyCost (D+1) S := by
  classical
  unfold greedyCost
  apply congrArg harmonic
  unfold greedySupport
  apply List.filter_congr
  intro d hd
  have hdD := List.mem_range.mp hd
  have he := h d (by omega)
  simp [he]

/-- Exact rational cost on the same endpoint, directly using the parent sum. -/
theorem harmonic_prefix_iff_mask {n D : Nat} {S : Nat → Prop}
    (C : Rat) (hG : Greedy n S) (hD : D < n) :
    greedyCost (D+1) S ≤ C ↔
      ∃ B : Nat → Prop, greedyCost (D+1) B ≤ C ∧
        Safe D B (fun p => n % p) ∧ Covers D B (fun p => n % p) := by
  constructor
  · intro hc
    exact ⟨S,hc,(prefix_iff_mask hG hD).mp (fun _ _ => Iff.rfl)⟩
  · rintro ⟨B,hc,hsafe,hcover⟩
    have he := harmonic_prefix_congr D
      ((prefix_iff_mask hG hD).mpr ⟨hsafe,hcover⟩)
    rwa [he] at hc

/-- Square-shell feasibility for the unscaled rational reciprocal sum. -/
theorem harmonic_shell_low_cost_iff (D : Nat) (C : Rat) :
    (∃ n, D*D+1 ≤ n ∧ n ≤ (D+1)*(D+1) ∧ D < n ∧
      greedyCost (D+1) (selected n) ≤ C) ↔
    (∃ n, ∃ B : Nat → Prop,
      D*D+1 ≤ n ∧ n ≤ (D+1)*(D+1) ∧ D < n ∧
      greedyCost (D+1) B ≤ C ∧ Safe D B (fun p => n % p) ∧
      Covers D B (fun p => n % p)) := by
  constructor
  · rintro ⟨n,hlo,hhi,hD,hc⟩
    obtain ⟨B,hB,hs,hc'⟩ :=
      (harmonic_prefix_iff_mask C (selected_greedy n) hD).mp hc
    exact ⟨n,B,hlo,hhi,hD,hB,hs,hc'⟩
  · rintro ⟨n,B,hlo,hhi,hD,hB,hs,hc⟩
    exact ⟨n,hlo,hhi,hD,
      (harmonic_prefix_iff_mask C (selected_greedy n) hD).mpr ⟨B,hB,hs,hc⟩⟩

#print axioms harmonic_prefix_congr
#print axioms harmonic_prefix_iff_mask
#print axioms harmonic_shell_low_cost_iff


end Erdos460.Acquisition.CRTCover
