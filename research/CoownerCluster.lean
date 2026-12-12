import AcquisitionFixedPoint

/-! Finite common-multiplier cancellation for actual selected marks.
Source labels may be arbitrary nonunit divisors, not only primes.
No analytic owner-excess estimate is assumed or concluded. -/
set_option autoImplicit false
set_option warningAsError true

namespace Erdos460.CoownerCluster
open Erdos460.Acquisition

/-- A shadow modulus coprime to the source mark is coprime to the multiplier. -/
theorem shadow_multiplier_coprime {M Q k p : Nat}
    (hcop : Nat.Coprime Q M) (hshadow : Q ∣ M+k*p) :
    Nat.Coprime Q k := by
  have hs := Nat.dvd_trans (Nat.gcd_dvd_left Q k) hshadow
  have hm := Nat.dvd_sub hs
    (Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_right Q k) p)
  rw [Nat.add_sub_cancel] at hm
  have hd := Nat.dvd_gcd (Nat.gcd_dvd_left Q k) hm
  change Nat.gcd Q M = 1 at hcop
  rw [hcop] at hd
  exact Nat.eq_one_of_dvd_one hd

/-- The common multiplier cancels from the difference of two shadows. -/
theorem common_shadow_modulus_dvd_gap {M Q k p r : Nat}
    (hpr : p ≤ r) (hcop : Nat.Coprime Q M)
    (hp : Q ∣ M+k*p) (hr : Q ∣ M+k*r) : Q ∣ r-p := by
  have hc := shadow_multiplier_coprime hcop hp
  have hd := Nat.dvd_sub hr hp
  have hm := Nat.mul_le_mul_left k hpr
  have he : M+k*r-(M+k*p) = k*(r-p) := by
    rw [Nat.mul_sub]
    omega
  rw [he] at hd
  exact hc.dvd_of_dvd_mul_left hd

/-- Every common factor belonging to a different actual selected mark
divides the unscaled source-label gap, including prime powers. -/
theorem actual_common_modulus_dvd_gap
    {n t b Q k p r : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (ht : Fresh n tau t) (hb : Fresh n tau b)
    (hbt : b ≠ t) (hpr : p ≤ r) (hkr : k*r ≤ t)
    (howner : Q ∣ n-b)
    (hp : Q ∣ n-(t-k*p)) (hr : Q ∣ n-(t-k*r)) :
    Q ∣ r-p := by
  have htn := ht.1
  have hkp := Nat.mul_le_mul_left k hpr
  have hc : Nat.Coprime Q (n-t) := Nat.Coprime.coprime_dvd_left howner
    (greedy_pairwise (schedule_to_greedy (ledger_to_schedule h)) hb ht hbt)
  rw [show n-(t-k*p)=n-t+k*p by omega] at hp
  rw [show n-(t-k*r)=n-t+k*r by omega] at hr
  exact common_shadow_modulus_dvd_gap hpr hc hp hr

/-- Complete shared gcd form; no chosen prime labels are needed. -/
theorem actual_shared_gcd_dvd_gap
    {n t b k p r : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (ht : Fresh n tau t) (hb : Fresh n tau b)
    (hbt : b ≠ t) (hpr : p ≤ r) (hkr : k*r ≤ t) :
    Nat.gcd (n-b) (Nat.gcd (n-(t-k*p)) (n-(t-k*r))) ∣ r-p := by
  apply actual_common_modulus_dvd_gap h ht hb hbt hpr hkr
  · exact Nat.gcd_dvd_left _ _
  · exact Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
  · exact Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)

/-- An earlier prime blocker cannot divide the common multiplier. -/
theorem earlier_blocker_not_dvd_multiplier
    {n t k p q : Nat} {tau : Nat → Nat}
    (ht : Fresh n tau t) (hkp : k*p ≤ t)
    (hq : Prime q) (hqd : q ∣ n-(t-k*p)) (hqt : tau q < t) :
    ¬ q ∣ k := by
  intro hqk
  have htn := ht.1
  rw [show n-(t-k*p)=n-t+k*p by omega] at hqd
  have hm := Nat.dvd_sub hqd (Nat.dvd_mul_right_of_dvd hqk p)
  rw [Nat.add_sub_cancel] at hm
  have hh := ht.2 q hq hm
  omega

/-- Shared earlier prime blockers pay the source-label gap, independently
of the common multiplier or the distance between the backward rows. -/
theorem earlier_shared_blocker_dvd_gap
    {n t k p r q : Nat} {tau : Nat → Nat}
    (ht : Fresh n tau t) (hpr : p ≤ r) (hkr : k*r ≤ t)
    (hq : Prime q) (hqp : q ∣ n-(t-k*p))
    (hqr : q ∣ n-(t-k*r)) (hqt : tau q < t) :
    q ∣ r-p := by
  have htn := ht.1
  have hkp := Nat.mul_le_mul_left k hpr
  have hc : Nat.Coprime q (n-t) := by
    apply (coprime_iff_no_common_prime (by have := hq.1; omega)).mpr
    intro s hs hsq hst
    have he : s = q := (hq.2 s hsq).resolve_left (by have := hs.1; omega)
    subst s
    have hh := ht.2 q hq hst
    omega
  rw [show n-(t-k*p)=n-t+k*p by omega] at hqp
  rw [show n-(t-k*r)=n-t+k*r by omega] at hqr
  exact common_shadow_modulus_dvd_gap hpr hc hqp hqr

/-- Every choice of earlier blockers larger than Y is injective on a
source-label interval of width Y. The shadow interval may have width kY. -/
theorem cluster_blocker_injective
    {n t k L Y : Nat} {tau : Nat → Nat}
    (ht : Fresh n tau t) (ps : List Nat) (blocker : Nat → Nat)
    (hspan : ∀ p ∈ ps, L ≤ p ∧ p ≤ L+Y)
    (hrows : ∀ p ∈ ps, k*p ≤ t)
    (hblocks : ∀ p ∈ ps, Prime (blocker p) ∧ Y < blocker p ∧
      blocker p ∣ n-(t-k*p) ∧ tau (blocker p) < t) :
    ∀ p ∈ ps, ∀ r ∈ ps, blocker p = blocker r → p = r := by
  intro p hp r hr he
  have hps := hspan p hp
  have hrs := hspan r hr
  have hpb := hblocks p hp
  have hrb := hblocks r hr
  by_cases hpr : p ≤ r
  · have hd := earlier_shared_blocker_dvd_gap ht hpr (hrows r hr)
      hpb.1 hpb.2.2.1 (by rw [he]; exact hrb.2.2.1) hpb.2.2.2
    by_cases hsame : p = r
    · exact hsame
    · have hh := Nat.le_of_dvd (by omega : 0 < r-p) hd
      omega
  · have hd := earlier_shared_blocker_dvd_gap ht (by omega : r ≤ p) (hrows p hp)
      hrb.1 hrb.2.2.1 (by rw [← he]; exact hpb.2.2.1) hrb.2.2.2
    have hh := Nat.le_of_dvd (by omega : 0 < p-r) hd
    omega

/-- An arbitrary nonunit divisor of the selected mark supplies a delayed
shadow. A multiplier mask excludes small primes and any specified owner
cut. Only labels q<t need masking, by strict chronological gap control. -/
theorem masked_divisor_shadow_blocker
    {n t k p Y : Nat} {tau : Nat → Nat} (h : Ledger n tau)
    (ht : Fresh n tau t) (hp : 1 < p) (hpm : p ∣ n-t)
    (hk : 0 < k) (hkp : k*p < t)
    (cut : Nat → Prop)
    (hsmall : ∀ q, Prime q → q ≤ Y → q ∣ k)
    (hmask : ∀ q, Prime q → q < t → cut (tau q) → q ∣ k) :
    ∃ q, Prime q ∧ Y < q ∧ q ∣ n-(t-k*p) ∧
      tau q < t-k*p ∧ ¬ cut (tau q) ∧ ¬ q ∣ k := by
  have htn := ht.1
  obtain ⟨r,hr,hrp⟩ := prime_factor hp
  have hrm : r ∣ n-t := Nat.dvd_trans hrp hpm
  have hrt : tau r = t := ((ledger_to_schedule h).owns r hr t htn).mpr ⟨ht,hrm⟩
  have hphit : p ∣ n-(t-k*p) := by
    rw [show n-(t-k*p)=n-t+k*p by omega]
    exact Nat.dvd_add hpm (Nat.dvd_mul_left p k)
  have hkp0 := Nat.mul_pos hk (by omega : 0 < p)
  obtain ⟨q,hq,_,hqd,hqt,hgap⟩ := delayed_gap h (by omega) hr
    (Nat.dvd_trans hrp hphit) (by omega)
  have hnk := earlier_blocker_not_dvd_multiplier ht (by omega) hq hqd (by omega)
  have hlarge : Y < q := by
    by_cases hqY : q ≤ Y
    · exact False.elim (hnk (hsmall q hq hqY))
    · omega
  exact ⟨q,hq,hlarge,hqd,hqt,fun hc => hnk (hmask q hq (by omega) hc),hnk⟩

/-- Prime co-acquisition specialization of the divisor theorem. -/
theorem masked_shadow_blocker
    {n t k p Y : Nat} {tau : Nat → Nat} (h : Ledger n tau)
    (ht : Fresh n tau t) (hp : Prime p) (hpt : tau p = t)
    (hk : 0 < k) (hkp : k*p < t)
    (cut : Nat → Prop)
    (hsmall : ∀ q, Prime q → q ≤ Y → q ∣ k)
    (hmask : ∀ q, Prime q → q < t → cut (tau q) → q ∣ k) :
    ∃ q, Prime q ∧ Y < q ∧ q ∣ n-(t-k*p) ∧
      tau q < t-k*p ∧ ¬ cut (tau q) ∧ ¬ q ∣ k := by
  have hi := h.incidence p hp (by have := ht.1; omega : tau p < n)
  rw [hpt] at hi
  exact masked_divisor_shadow_blocker h ht hp.1 hi hk hkp cut hsmall hmask

/-- One common mask turns a cluster of nonunit divisors into distinct
positive blocker labels outside an arbitrary owner cut containing zero. -/
theorem masked_cluster_family
    {n t k L Y : Nat} {tau : Nat → Nat} (h : Ledger n tau)
    (ht : Fresh n tau t) (hk : 0 < k) (ps : List Nat)
    (hsource : ∀ p ∈ ps, 1 < p ∧ p ∣ n-t)
    (hspan : ∀ p ∈ ps, L ≤ p ∧ p ≤ L+Y)
    (hrows : ∀ p ∈ ps, k*p < t)
    (cut : Nat → Prop) (hzero : cut 0)
    (hsmall : ∀ q, Prime q → q ≤ Y → q ∣ k)
    (hmask : ∀ q, Prime q → q < t → cut (tau q) → q ∣ k) :
    ∃ blocker : Nat → Nat,
      (∀ p ∈ ps, Prime (blocker p) ∧ Y < blocker p ∧
        blocker p ∣ n-(t-k*p) ∧ 0 < tau (blocker p) ∧
        tau (blocker p) < t-k*p ∧ ¬ cut (tau (blocker p))) ∧
      (∀ p ∈ ps, ∀ r ∈ ps, blocker p = blocker r → p = r) := by
  classical
  have hex : ∀ p, p ∈ ps → ∃ q, Prime q ∧ Y < q ∧
      q ∣ n-(t-k*p) ∧ tau q < t-k*p ∧ ¬ cut (tau q) ∧ ¬ q ∣ k := by
    intro p hp
    exact masked_divisor_shadow_blocker h ht (hsource p hp).1 (hsource p hp).2
      hk (hrows p hp) cut hsmall hmask
  let blocker := fun p => if hp : p ∈ ps then Classical.choose (hex p hp) else 0
  have hb : ∀ p ∈ ps, Prime (blocker p) ∧ Y < blocker p ∧
      blocker p ∣ n-(t-k*p) ∧ tau (blocker p) < t-k*p ∧
      ¬ cut (tau (blocker p)) ∧ ¬ blocker p ∣ k := by
    intro p hp
    simpa only [blocker,dite_eq_left hp] using Classical.choose_spec (hex p hp)
  refine ⟨blocker,?_,?_⟩
  · intro p hp
    have hbp := hb p hp
    have hpos : 0 < tau (blocker p) := by
      by_cases hz : tau (blocker p) = 0
      · apply False.elim
        apply hbp.2.2.2.2.1
        rw [hz]
        exact hzero
      · omega
    exact ⟨hbp.1,hbp.2.1,hbp.2.2.1,hpos,hbp.2.2.2.1,hbp.2.2.2.2.1⟩
  · apply cluster_blocker_injective ht ps blocker hspan
      (fun p hp => Nat.le_of_lt (hrows p hp))
    intro p hp
    have hbp := hb p hp
    exact ⟨hbp.1,hbp.2.1,hbp.2.2.1,Nat.lt_of_lt_of_le hbp.2.2.2.1 (Nat.sub_le _ _)⟩

private theorem prime_coprime_list {q : Nat} (hq : Prime q) :
    ∀ qs : List Nat, (∀ r ∈ qs, Prime r ∧ q ≠ r) → Nat.Coprime q qs.prod
  | [], _ => Nat.coprime_one_right _
  | r::rs,hr => by
    have hqr : Nat.Coprime q r := by
      apply (coprime_iff_no_common_prime (by have := hq.1; omega)).mpr
      intro s hs hsq hsr
      have heq : s = q := (hq.2 s hsq).resolve_left (by have := hs.1; omega)
      have her : s = r := ((hr r (by simp)).1.2 s hsr).resolve_left (by have := hs.1; omega)
      exact (hr r (by simp)).2 (heq.symm.trans her)
    simpa only [List.prod_cons] using hqr.mul_right
      (prime_coprime_list hq rs (fun s hs => hr s (by simp [hs])))

private theorem prime_list_product_dvd {m : Nat} :
    ∀ qs : List Nat, qs.Nodup → (∀ q ∈ qs, Prime q) →
      (∀ q ∈ qs, q ∣ m) → qs.prod ∣ m
  | [], _, _, _ => Nat.one_dvd _
  | q::qs,hn,hp,hd => by
    have hnd := List.nodup_cons.mp hn
    have hc : Nat.Coprime q qs.prod := prime_coprime_list (hp q (by simp)) qs (by
      intro r hr
      refine ⟨hp r (by simp [hr]),?_⟩
      intro he
      subst r
      exact hnd.1 hr)
    simpa only [List.prod_cons] using hc.mul_dvd_of_dvd_of_dvd (hd q (by simp))
      (prime_list_product_dvd qs hnd.2 (fun r hr => hp r (by simp [hr]))
        (fun r hr => hd r (by simp [hr])))

private theorem lower_power_product (B : Nat) :
    ∀ qs : List Nat, (∀ q ∈ qs, B ≤ q) → B^qs.length ≤ qs.prod
  | [], _ => by simp
  | q::qs,h => by
    simpa only [List.length_cons,List.prod_cons,Nat.pow_succ,Nat.mul_comm] using
      Nat.mul_le_mul (lower_power_product B qs (fun r hr => h r (by simp [hr])))
        (h q (by simp))

/-- Distinct labels can still share one earlier owner. That actual mark
must then contain their product; this is not distinct-owner matching. -/
theorem cluster_owner_product_cost
    {n t b k L Y : Nat} {tau : Nat → Nat} (h : Ledger n tau)
    (ht : Fresh n tau t) (hb : b < n)
    (ps : List Nat) (hn : ps.Nodup) (blocker : Nat → Nat)
    (hspan : ∀ p ∈ ps, L ≤ p ∧ p ≤ L+Y)
    (hrows : ∀ p ∈ ps, k*p ≤ t)
    (hblocks : ∀ p ∈ ps, Prime (blocker p) ∧ Y < blocker p ∧
      blocker p ∣ n-(t-k*p) ∧ tau (blocker p) < t)
    (howner : ∀ p ∈ ps, tau (blocker p) = b) :
    (ps.map blocker).prod ∣ n-b ∧ (Y+1)^ps.length ≤ n-b := by
  have hinj := cluster_blocker_injective ht ps blocker hspan hrows hblocks
  have hnd : (ps.map blocker).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp hn)
    intro p r hp hr hne he
    exact hne (hinj p hp r hr he)
  have hprime : ∀ q ∈ ps.map blocker, Prime q := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    exact (hblocks p hp).1
  have hdiv : (ps.map blocker).prod ∣ n-b := prime_list_product_dvd
      (ps.map blocker) hnd hprime (by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    have ho := howner p hp
    have hi := h.incidence (blocker p) (hblocks p hp).1 (by omega)
    rwa [ho] at hi)
  refine ⟨hdiv,?_⟩
  have hpw := lower_power_product (Y+1) (ps.map blocker) (by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    have hh := (hblocks p hp).2.1
    omega)
  rw [List.length_map] at hpw
  exact Nat.le_trans hpw (Nat.le_of_dvd (by omega : 0 < n-b) hdiv)

/-- Arithmetic parts of the actual n=1249 positive fixture. Actual selection
and ownership are additionally reconstructed by the independent gcd scan. -/
theorem positive_fixture_arithmetic :
    1249-24 = 5*5*7*7 ∧ 24-2*5 = 14 ∧ 24-2*7 = 10 ∧
    13 ∣ 1249-14 ∧ 3 ∣ 1249-10 ∧ 13*3 ∣ 1249-1 ∧
    Nat.Coprime (1249-1) (1249-24) ∧ 2 < 14-10 := by decide

theorem multiplier_mismatch_boundary :
    3 ∣ 118-(41-1*7) ∧ 3 ∣ 118-(41-2*11) ∧ ¬ 3 ∣ 11-7 := by decide

theorem freshness_boundary :
    3 ∣ 142-(37-3*5) ∧ 3 ∣ 142-(37-3*7) ∧ ¬ 3 ∣ 7-5 ∧
    ¬ Nat.Coprime (142-1) (142-37) := by decide

#print axioms shadow_multiplier_coprime
#print axioms common_shadow_modulus_dvd_gap
#print axioms actual_common_modulus_dvd_gap
#print axioms actual_shared_gcd_dvd_gap
#print axioms earlier_blocker_not_dvd_multiplier
#print axioms earlier_shared_blocker_dvd_gap
#print axioms cluster_blocker_injective
#print axioms masked_divisor_shadow_blocker
#print axioms masked_shadow_blocker
#print axioms masked_cluster_family
#print axioms cluster_owner_product_cost
#print axioms positive_fixture_arithmetic
#print axioms multiplier_mismatch_boundary
#print axioms freshness_boundary

end Erdos460.CoownerCluster
