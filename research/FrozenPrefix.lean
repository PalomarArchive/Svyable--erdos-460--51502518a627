import AcquisitionFixedPoint
import FourQ

/-!
# Frozen acquisition prefix: an exact variable-scale sieve

For a fixed actual schedule, the membership decisions for rough candidate
marks in the next twice-roughness interval depend only on the already
acquired prime mask. The interval may begin at any height and may depend
on the endpoint. Exact support equality transports every offset weight.
-/

set_option warningAsError true

namespace Erdos460.FrozenPrefix

open Erdos460.Acquisition

/-- Restrict the anchor-included recurrence to positive strict offsets.
This explicitly joins the acquisition and four-q proof interfaces. -/
theorem positive_rule {n : Nat} {S : Nat → Prop} (h : Greedy n S) :
    Erdos460SecondWindow.Greedy n S := by
  intro d hd hdn
  constructor
  · intro hs
    have hprev := ((h d).mp hs).2
    have hz := greedy_zero h (by omega : 0 < n)
    refine ⟨?_, ?_⟩
    · simpa only [Nat.sub_zero] using hprev 0 hd hz
    · intro a _ ha hsa
      exact hprev a ha hsa
  · rintro ⟨hc, hp⟩
    apply (h d).mpr
    refine ⟨hdn, ?_⟩
    intro a ha hsa
    by_cases h0 : a = 0
    · subst a
      simpa only [Nat.sub_zero] using hc
    · exact hp a (by omega) ha hsa

/-- The earlier four-q certificate therefore applies to the actual
acquisition schedule, rather than to a freestanding membership predicate. -/
theorem schedule_fourq_iff {n q d : Nat} {tau : Nat → Nat}
    (h : Schedule n tau) (hq : 3 ≤ q) (hn : n % 2 = 0)
    (hs : Erdos460SecondWindow.SmallCovered n q)
    (hd : 1 < d) (hdn : d < n) (hdq : d ≤ 4*q)
    (hc : Nat.Coprime (n-d) n) :
    ¬ Fresh n tau d ↔ ∃ a g, Erdos460FourQ.EarlyOwner n q a ∧
      0 < a ∧ a < d ∧ q ≤ g ∧ g ∣ n-a ∧ d = a+2*g :=
  Erdos460FourQ.four_window_rejection_iff
    (positive_rule (schedule_to_greedy h)) hq hn hs hd hdn hdq hc

/-- Only primes actually acquired by the inclusive cut H are forbidden. -/
def Snapshot (n H : Nat) (tau : Nat → Nat) (d : Nat) : Prop :=
  ∀ p, Prime p → p ∣ n-d → H < tau p

/-- Every prime factor of the translated mark is at least R. -/
def RoughAt (n R d : Nat) : Prop :=
  ∀ p, Prime p → p ∣ n-d → R ≤ p

/-- A prime dividing the endpoint is owned by offset zero. -/
theorem anchor_owner {n p : Nat} {tau : Nat → Nat}
    (h : Schedule n tau) (hn : 0 < n) (hp : Prime p) (hpn : p ∣ n) :
    tau p = 0 := by
  apply (h.owns p hp 0 hn).mpr
  exact ⟨⟨hn, fun _ _ _ => Nat.zero_le _⟩, by simpa only [Nat.sub_zero] using hpn⟩

/-- Passing the frozen mask implies passing the original anchor test. -/
theorem snapshot_anchor_coprime {n H d : Nat} {tau : Nat → Nat}
    (h : Schedule n tau) (hdn : d < n) (hs : Snapshot n H tau d) :
    Nat.Coprime (n-d) n := by
  apply (coprime_iff_no_common_prime (by omega : 0 < n-d)).mpr
  intro p hp hpd hpn
  have ht := anchor_owner h (by omega : 0 < n) hp hpn
  have hh := hs p hp hpd
  omega

/-- For two positive anchor-eligible marks at an even endpoint, any
nontrivial common divisor p consumes a gap of at least 2p.
Primality is not required for this arithmetic step. -/
theorem even_owner_gap {n a d p : Nat}
    (hn : n % 2 = 0) (had : a < d) (hdn : d < n)
    (hca : Nat.Coprime (n-a) n) (hcd : Nat.Coprime (n-d) n)
    (_hp : 0 < p) (hpa : p ∣ n-a) (hpd : p ∣ n-d) :
    a + 2*p ≤ d := by
  have hpn : Nat.Coprime p n := hcd.coprime_dvd_left hpd
  have hpo := Erdos460SecondWindow.eligible_odd hn hpn
  have hao := Erdos460SecondWindow.eligible_odd hn
    ((Erdos460SecondWindow.coprime_offset (by omega : a ≤ n)).mp hca)
  have hdo := Erdos460SecondWindow.eligible_odd hn
    ((Erdos460SecondWindow.coprime_offset (by omega : d ≤ n)).mp hcd)
  have hgap : p ∣ d-a := by
    have hh := Nat.dvd_sub hpa hpd
    rwa [show (n-a)-(n-d)=d-a by omega] at hh
  obtain ⟨k,hk⟩ := hgap
  have hkm : (d-a) % 2 = k % 2 := by
    rw [hk, Nat.mul_mod, hpo]
    simp
  have hkEven : k % 2 = 0 := by omega
  have hkpos : 0 < k := by
    apply Classical.byContradiction
    intro hh
    have hk0 : k = 0 := by omega
    simp [hk0] at hk
    omega
  have h2 : 2*p ≤ p*k := by
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left p (show 2 ≤ k by omega)
  omega

/-- A rough mark in the next 2R offsets is decided exactly by the
historical mask at H, with no condition on the relative sizes of H and R.
The endpoint is fixed; there is no replacement by arbitrary schedules. -/
theorem snapshot_iff {n H R d : Nat} {tau : Nat → Nat}
    (h : Schedule n tau) (hn : n % 2 = 0)
    (hHd : H < d) (hdn : d < n) (hspan : d ≤ H+2*R)
    (hr : RoughAt n R d) :
    Fresh n tau d ↔ Snapshot n H tau d := by
  constructor
  · intro hf p hp hpd
    have hh := hf.2 p hp hpd
    omega
  · intro hs
    refine ⟨hdn, ?_⟩
    intro p hp hpd
    by_cases ht : d ≤ tau p
    · exact ht
    · have hHa := hs p hp hpd
      have had : tau p < d := by omega
      have ⟨hfa,hpa⟩ := (h.owns p hp (tau p) (by omega : tau p < n)).mp rfl
      have hg := schedule_to_greedy h
      have hz := greedy_zero hg (by omega : 0 < n)
      have hca : Nat.Coprime (n-tau p) n := by
        have hc := ((hg (tau p)).mp hfa).2 0 (by omega) hz
        simpa only [Nat.sub_zero] using hc
      have hcd := snapshot_anchor_coprime h hdn hs
      have hgap := even_owner_gap hn had hdn hca hcd (by have := hp.1; omega) hpa hpd
      have hpr := hr p hp hpd
      omega

/-- Every rejected row in the eligible rough slab has a real earlier
prime owner by the frozen cut, not merely an arbitrary covering prime. -/
theorem snapshot_rejection_iff {n H R d : Nat} {tau : Nat → Nat}
    (h : Schedule n tau) (hn : n % 2 = 0)
    (hHd : H < d) (hdn : d < n) (hspan : d ≤ H+2*R)
    (hr : RoughAt n R d) :
    ¬ Fresh n tau d ↔ ∃ p, Prime p ∧ p ∣ n-d ∧ tau p ≤ H := by
  rw [snapshot_iff h hn hHd hdn hspan hr]
  constructor
  · intro hnot
    apply Classical.byContradiction
    intro hno
    apply hnot
    intro p hp hpd
    by_cases ht : H < tau p
    · exact ht
    · exact False.elim (hno ⟨p,hp,hpd,by omega⟩)
  · rintro ⟨p,hp,hpd,ht⟩ hs
    have hh := hs p hp hpd
    omega

/-- Canonical survivor support from an arbitrary list of target offsets. -/
noncomputable def snapshotSupport (n H : Nat) (tau : Nat → Nat) (D : List Nat) : List Nat :=
  open Classical in
  D.filter fun d => decide (Snapshot n H tau d)

noncomputable def freshSupport (n : Nat) (tau : Nat → Nat) (D : List Nat) : List Nat :=
  open Classical in
  D.filter fun d => decide (Fresh n tau d)

/-- Exact support identity, hence valid for arbitrary signed weights too.
All target hypotheses refer to the same actual endpoint and schedule. -/
theorem snapshot_support_eq {n H R : Nat} {tau : Nat → Nat} (D : List Nat)
    (h : Schedule n tau) (hn : n % 2 = 0)
    (hD : ∀ d ∈ D, H < d ∧ d < n ∧ d ≤ H+2*R ∧ RoughAt n R d) :
    freshSupport n tau D = snapshotSupport n H tau D := by
  classical
  unfold freshSupport snapshotSupport
  apply List.filter_congr
  intro d hd
  obtain ⟨hHd,hdn,hspan,hr⟩ := hD d hd
  simp [snapshot_iff h hn hHd hdn hspan hr]

/-- In particular the exact reciprocal cost of every such target slab
is the frozen-sieve cost, without an overcount or a probabilistic estimate. -/
theorem snapshot_harmonic_eq {n H R : Nat} {tau : Nat → Nat} (D : List Nat)
    (h : Schedule n tau) (hn : n % 2 = 0)
    (hD : ∀ d ∈ D, H < d ∧ d < n ∧ d ≤ H+2*R ∧ RoughAt n R d) :
    harmonic (freshSupport n tau D) = harmonic (snapshotSupport n H tau D) := by
  rw [snapshot_support_eq D h hn hD]

/-- Prime-specific historical deadlines at every strict positive offset.
No roughness cutoff or fixed window is needed. The anchor is tested separately. -/
def Lagged (n : Nat) (tau : Nat → Nat) (d : Nat) : Prop :=
  Nat.Coprime (n-d) n ∧ ∀ p, Prime p → p ∣ n-d → d < tau p+2*p

/-- Global exact lagged-mask reformulation: after the anchor test, every
prime is irrelevant until twice its own value after its actual acquisition. -/
theorem lagged_iff {n d : Nat} {tau : Nat → Nat}
    (h : Schedule n tau) (hn : n % 2 = 0) (hd : 0 < d) (hdn : d < n) :
    Fresh n tau d ↔ Lagged n tau d := by
  have hg := schedule_to_greedy h
  have hz := greedy_zero hg (by omega : 0 < n)
  constructor
  · intro hf
    refine ⟨?_, ?_⟩
    · have hc := ((hg d).mp hf).2 0 hd hz
      simpa only [Nat.sub_zero] using hc
    · intro p hp hpd
      have hh := hf.2 p hp hpd
      have hp1 := hp.1
      omega
  · rintro ⟨hcd,hl⟩
    refine ⟨hdn, ?_⟩
    intro p hp hpd
    by_cases ht : d ≤ tau p
    · exact ht
    · have had : tau p < d := by omega
      have ⟨hfa,hpa⟩ := (h.owns p hp (tau p) (by omega : tau p < n)).mp rfl
      have ha0 : tau p ≠ 0 := by
        intro he
        rw [he, Nat.sub_zero] at hpa
        exact (Nat.not_coprime_of_dvd_of_dvd hp.1 hpd hpa) hcd
      have hca : Nat.Coprime (n-tau p) n := by
        have hc := ((hg (tau p)).mp hfa).2 0 (by omega) hz
        simpa only [Nat.sub_zero] using hc
      have hgap := even_owner_gap hn had hdn hca hcd (by have := hp.1; omega) hpa hpd
      have hbound := hl p hp hpd
      omega

/-- The delayed-mask representation transports the full positive support,
not merely a prefix or an average. -/
noncomputable def laggedSupport (n : Nat) (tau : Nat → Nat) : List Nat :=
  open Classical in
  (List.range n).filter fun d => decide (0 < d ∧ Lagged n tau d)

theorem full_lagged_support_eq {n : Nat} {tau : Nat → Nat}
    (h : Schedule n tau) (hn : n % 2 = 0) :
    greedySupport n (Fresh n tau) = laggedSupport n tau := by
  classical
  unfold greedySupport laggedSupport
  apply List.filter_congr
  intro d hd
  have hdn := List.mem_range.mp hd
  by_cases hdpos : 0 < d
  · simp [hdpos, lagged_iff h hn hdpos hdn]
  · simp [hdpos]

theorem full_lagged_cost_eq {n : Nat} {tau : Nat → Nat}
    (h : Schedule n tau) (hn : n % 2 = 0) :
    greedyCost n (Fresh n tau) = harmonic (laggedSupport n tau) := by
  unfold greedyCost
  rw [full_lagged_support_eq h hn]

/-- A different cut and roughness can be chosen for every target. -/
noncomputable def adaptiveSupport (n : Nat) (tau : Nat → Nat)
    (cut : Nat → Nat) (D : List Nat) : List Nat :=
  open Classical in
  D.filter fun d => decide (Snapshot n (cut d) tau d)

theorem adaptive_support_eq {n : Nat} {tau cut radius : Nat → Nat}
    (D : List Nat) (h : Schedule n tau) (hn : n % 2 = 0)
    (hD : ∀ d ∈ D, cut d < d ∧ d < n ∧
      d ≤ cut d+2*radius d ∧ RoughAt n (radius d) d) :
    freshSupport n tau D = adaptiveSupport n tau cut D := by
  classical
  unfold freshSupport adaptiveSupport
  apply List.filter_congr
  intro d hd
  obtain ⟨hh,hdn,hs,hr⟩ := hD d hd
  simp [snapshot_iff h hn hh hdn hs hr]

/-- The 2R inclusive boundary cannot be extended by one in general.
For n=14 the prime 3 is acquired at offset 5 and rejects offset 11.
The frozen mask at H=4 misses that owner, although the mark is 3-rough. -/
theorem sharp_snapshot_boundary {tau : Nat → Nat} (h : Schedule 14 tau) :
    tau 3 = 5 ∧ RoughAt 14 3 11 ∧ Snapshot 14 4 tau 11 ∧
      ¬ Fresh 14 tau 11 := by
  have hg := schedule_to_greedy h
  have hz := greedy_zero hg (by decide : 0 < 14)
  have h2 : ¬ Fresh 14 tau 2 := by
    intro hf
    have hc := ((hg 2).mp hf).2 0 (by decide) hz
    exact (by decide : ¬ Nat.Coprime (14-2) (14-0)) hc
  have h5 : Fresh 14 tau 5 := by
    apply (hg 5).mpr
    refine ⟨by decide, ?_⟩
    intro a ha hfa
    have hcases : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
    rcases hcases with he | he | he | he | he
    · subst a; decide
    · subst a; decide
    · subst a; exact False.elim (h2 hfa)
    · subst a; decide
    · subst a; decide
  have hprime3 : Prime 3 := by
    refine ⟨by decide, ?_⟩
    intro a ha
    have hle := Nat.le_of_dvd (by decide : 0 < 3) ha
    have hcases : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
    rcases hcases with he | he | he | he
    · subst a; exact False.elim ((by decide : ¬ 0 ∣ 3) ha)
    · exact Or.inl he
    · subst a; exact False.elim ((by decide : ¬ 2 ∣ 3) ha)
    · exact Or.inr he
  have ht : tau 3 = 5 :=
    (h.owns 3 hprime3 5 (by decide)).mpr ⟨h5, by decide⟩
  have hfactor : ∀ p, Prime p → p ∣ 14-11 → p = 3 := by
    intro p hp hdvd
    have hh := hprime3.2 p (by simpa using hdvd)
    have hp1 := hp.1
    omega
  refine ⟨ht, ?_, ?_, ?_⟩
  · intro p hp hpd
    have he := hfactor p hp hpd
    omega
  · intro p hp hpd
    rw [hfactor p hp hpd, ht]
    decide
  · intro hf
    have hh := hf.2 3 hprime3 (by decide)
    omega

#print axioms positive_rule
#print axioms schedule_fourq_iff
#print axioms anchor_owner
#print axioms snapshot_anchor_coprime
#print axioms even_owner_gap
#print axioms snapshot_iff
#print axioms snapshot_rejection_iff
#print axioms snapshot_support_eq
#print axioms snapshot_harmonic_eq
#print axioms lagged_iff
#print axioms full_lagged_support_eq
#print axioms full_lagged_cost_eq
#print axioms adaptive_support_eq
#print axioms sharp_snapshot_boundary

end Erdos460.FrozenPrefix
