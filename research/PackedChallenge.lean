import research.DyadicToll

namespace Erdos460.Packed
open Erdos460.Acquisition
open Classical

def Eligible (n d : Nat) : Prop :=
  0 < d ∧ d < n ∧ Nat.Coprime (n-d) n

/-- Competitors are arbitrary compatible positive offsets. -/
structure Packing (n : Nat) (T : Nat → Prop) : Prop where
  valid : ∀ d, T d → Eligible n d
  apart : ∀ a b, T a → T b → a ≠ b → Nat.Coprime (n-a) (n-b)

def positive (S : Nat → Prop) (d : Nat) := 0 < d ∧ S d

theorem packed {n : Nat} {S : Nat → Prop} (h : Greedy n S) :
    Packing n (positive S) where
  valid d hd := by
    have lt := ((h d).mp hd.2).1
    have c := greedy_pairwise h hd.2 (greedy_zero h (by omega)) (Nat.ne_of_gt hd.1)
    exact ⟨hd.1,lt,c⟩
  apart _ _ ha hb := greedy_pairwise h ha.2 hb.2

noncomputable def bill (T : Nat → Prop) (d : Nat) : Rat :=
  if T d then w d else 0

theorem actual_cost (m : Nat) (S : Nat → Prop) :
    total m (bill (positive S)) = greedyCost m S := by
  unfold greedyCost greedySupport harmonic
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [total, ih, List.range_succ, List.filter_append, List.map_append, List.sum_append]
    by_cases h : 0 < m ∧ S m
    · simp [bill, positive, h, Rat.add_zero, w]
      <;> rfl
    · simp [bill, positive, h]

/-- Only these offsets can earn points. No primality test on n-d itself is needed. -/
def Short (n d : Nat) : Prop :=
  ∀ p, Prime p → p ∣ n-d → d < scale p.log2

noncomputable def points (n : Nat) (T : Nat → Prop) (d : Nat) : Rat :=
  if T d ∧ Short n d then w d else 0

noncomputable def tax (n : Nat) (T : Nat → Prop) (d p : Nat) : Rat :=
  if T d ∧ Prime p ∧ p ∣ n-d then toll p else 0

theorem tax_nn (n : Nat) (T : Nat → Prop) (d p : Nat) : 0 ≤ tax n T d p := by
  unfold tax
  split
  · exact toll_nonneg p
  · exact Rat.le_refl

theorem unique_tax {n : Nat} {T : Nat → Prop} (ht : Packing n T) (p : Nat) :
    total n (fun d => tax n T d p) ≤ toll p := by
  by_cases h : ∃ d, T d ∧ Prime p ∧ p ∣ n-d
  · obtain ⟨d,hd,hp,hpd⟩ := h
    rw [single (ht.valid d hd).2.1]
    · simp only [tax, hd, hp, hpd, and_self, ite_true]
      exact Rat.le_refl
    · intro j _ jne
      unfold tax
      split
      · next hj => exact False.elim (Nat.not_coprime_of_dvd_of_dvd hp.1 hj.2.2 hpd
          (ht.apart j d hj.1 hd jne))
      · rfl
  · have he : ∀ d, ¬(T d ∧ Prime p ∧ p ∣ n-d) := fun d hd => h ⟨d,hd⟩
    simp only [tax, he, ite_false, zeros]
    exact toll_nonneg p

theorem offset_tax {n : Nat} {T : Nat → Prop} (ht : Packing n T) (d : Nat) :
    bill T d ≤ points n T d + total n (tax n T d) := by
  have nn := nonneg (n := n) (f := tax n T d) fun p _ => tax_nn n T d p
  by_cases hd : T d
  · by_cases hs : Short n d
    · simp only [bill, points, hd, hs, and_self, ite_true]
      grind
    · have hex : ∃ p, Prime p ∧ p ∣ n-d ∧ scale p.log2 ≤ d := by
        apply Classical.byContradiction
        intro h
        exact hs fun p hp hpd => Nat.lt_of_not_ge fun hle => h ⟨p,hp,hpd,hle⟩
      obtain ⟨p,hp,hpd,hle⟩ := hex
      obtain ⟨hdp,hdn,_⟩ := ht.valid d hd
      have hpn := Nat.le_of_dvd (by omega : 0 < n-d) hpd
      have h₁ := one_le (n := n) (f := tax n T d) (show p < n by omega)
        fun q _ => tax_nn n T d q
      have h₂ := wmono (scale_pos (kpos hp.1)) hle
      simp only [tax, hd, hp, hpd, and_self, ite_true, toll, ite_eq_right
        (Nat.not_lt.mpr hp.1)] at h₁
      simp only [bill, points, hd, hs, and_false, ite_true, ite_false, Rat.zero_add]
      exact Rat.le_trans h₂ h₁
  · simp only [bill, points, hd, false_and, ite_false, Rat.zero_add]
    exact nn

/-- Deterministic, uniform, no sieve hypothesis and no greedy hypothesis. -/
theorem truncate {n : Nat} {T : Nat → Prop} (ht : Packing n T) :
    total n (bill T) ≤ total n (points n T) + 1 := by
  have h := mono (n := n) (f := bill T)
    (g := fun d => points n T d + total n (tax n T d)) fun d _ => offset_tax ht d
  rw [add, swap] at h
  have h' := mono (n := n) (f := fun p => total n (fun d => tax n T d p))
    (g := toll) fun p _ => unique_tax ht p
  exact Rat.le_trans h (Rat.add_le_add_left.mpr (Rat.le_trans h' (toll_bound n)))

#print axioms actual_cost
#print axioms truncate

/-- A possible substitution of an earlier offset for a later one. -/
def Hits (n a d : Nat) := a < d ∧ ¬ Nat.Coprime (n-d) (n-a)

/-- A static exclusion certificate. To exclude b outside T, exhibit a prior
T-neighbor d for which every still-possible earlier substitute has been excluded.
All such dependencies are strictly decreasing. -/
def Closed (n : Nat) (T U : Nat → Prop) : Prop :=
  ∀ b, Eligible n b → ¬T b →
    (∀ d, T d → Hits n d b → ∃ a, U a ∧ Hits n a d) → U b

theorem earlier {n d : Nat} {S T : Nat → Prop}
    (hs : Greedy n S) (ht : Packing n T) (hd : T d) (hn : ¬ S d) :
    ∃ a, positive S a ∧ ¬ T a ∧ Hits n a d := by
  obtain ⟨_,hlt,hanchor⟩ := ht.valid d hd
  apply Classical.byContradiction
  intro h
  apply hn
  refine (hs d).mpr ⟨hlt, ?_⟩
  intro a ha hsa
  by_cases he : a = 0
  · subst a; exact hanchor
  by_cases hta : T a
  · exact ht.apart d a hd hta (by omega)
  apply Classical.byContradiction
  intro hc
  exact h ⟨a, ⟨by omega,hsa⟩, hta, ha,hc⟩

theorem forced_open {n : Nat} {S T U : Nat → Prop}
    (hs : Greedy n S) (ht : Packing n T) (hu : Closed n T U)
    (b : Nat) (hb : positive S b) (hnt : ¬ T b) : U b := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    apply hu b ((packed hs).valid b hb) hnt
    intro d hd hdb
    have hns : ¬ S d := fun hsd =>
      hdb.2 (greedy_pairwise hs hb.2 hsd (Nat.ne_of_gt hdb.1))
    obtain ⟨a,ha,hna,had⟩ := earlier hs ht hd hns
    exact ⟨a, ih a (Nat.lt_trans had.1 hdb.1) ha hna, had⟩

theorem closed_empty {n : Nat} {S : Nat → Prop} (hs : Greedy n S) :
    Closed n (positive S) (fun _ => False) := by
  intro b he hnt hx
  have hns : ¬ S b := fun hb => hnt ⟨he.1,hb⟩
  apply hns
  refine (hs b).mpr ⟨he.2.1, ?_⟩
  intro d hd hsd
  by_cases e : d = 0
  · subst d; exact he.2.2
  apply Classical.byContradiction
  intro hn
  obtain ⟨_,hf,_⟩ := hx d ⟨by omega,hsd⟩ ⟨hd,hn⟩
  exact hf


noncomputable def claim (n : Nat) (T : Nat → Prop) (b d : Nat) : Rat :=
  if b = d ∨ Hits n b d then points n T d else 0

noncomputable def load (n : Nat) (T : Nat → Prop) (b : Nat) : Rat :=
  total n (claim n T b)

theorem claim_nn {n : Nat} {T : Nat → Prop} (ht : Packing n T) (b d : Nat) :
    0 ≤ claim n T b d := by
  unfold claim points
  split
  · split
    · next h => exact Rat.le_of_lt (wpos (ht.valid d h.1).1)
    · exact Rat.le_refl
  · exact Rat.le_refl

theorem self_load {n b : Nat} {T : Nat → Prop} (ht : Packing n T) (hb : T b) :
    load n T b ≤ w b := by
  have he := ht.valid b hb
  unfold load
  rw [single he.2.1]
  · simp only [claim, true_or, ite_true, points]
    split
    · exact Rat.le_refl
    · exact Rat.le_of_lt (wpos he.1)
  · intro d _ hne
    by_cases hd : T d
    · have hc := ht.apart d b hd hb hne
      simp [claim, Ne.symm hne, Hits, hc]
    · simp [claim, points, hd]

noncomputable def row (n : Nat) (T S : Nat → Prop) (d b : Nat) : Rat :=
  if positive S b then claim n T b d else 0

theorem cover {n : Nat} {T S : Nat → Prop} (ht : Packing n T) (hs : Greedy n S)
    (d : Nat) : points n T d ≤ total n (row n T S d) := by
  have nn : ∀ b, b < n → 0 ≤ row n T S d b := by
    intro b _
    unfold row
    split
    · exact claim_nn ht _ _
    · exact Rat.le_refl
  by_cases hd : T d
  · have hex : ∃ b, positive S b ∧ (b = d ∨ Hits n b d) := by
      by_cases h : S d
      · exact ⟨d,⟨(ht.valid d hd).1,h⟩,Or.inl rfl⟩
      · obtain ⟨b,hb,_,hbd⟩ := earlier hs ht hd h
        exact ⟨b,hb,Or.inr hbd⟩
    obtain ⟨b,hb,hbd⟩ := hex
    have hl := one_le ((hs b).mp hb.2).1 nn
    simpa only [row, hb, ite_true, claim, hbd] using hl
  · simp only [points, hd, false_and, ite_false]
    exact nonneg nn

/-- Fees need only be controlled simultaneously on compatible open centers. -/
def Budget (n : Nat) (T U : Nat → Prop) (fee : Nat → Rat) (E : Rat) : Prop :=
  (∀ b, Eligible n b → ¬ T b → U b → load n T b ≤ w b + fee b) ∧
  ∀ B : Nat → Prop, Packing n B → (∀ b, B b → ¬ T b ∧ U b) →
    total n (fun b => if B b then fee b else 0) ≤ E

theorem transfer {n : Nat} {S T U : Nat → Prop} {fee : Nat → Rat} {E : Rat}
    (hs : Greedy n S) (ht : Packing n T) (hu : Closed n T U) (hf : Budget n T U fee E) :
    total n (points n T) ≤ greedyCost n S + E := by
  let B := fun b => positive S b ∧ ¬ T b
  have hp := packed hs
  have pb : Packing n B :=
    ⟨fun b h => hp.valid b h.1, fun a b ha hb => hp.apart a b ha.1 hb.1⟩
  have he := hf.2 B pb (fun b h => ⟨h.2,forced_open hs ht hu b h.1 h.2⟩)
  have h := mono (n := n) (f := points n T) (g := fun d => total n (row n T S d))
    fun d _ => cover ht hs d
  rw [swap] at h
  have hc : ∀ b, b < n → total n (fun d => row n T S d b) ≤
      bill (positive S) b + (if B b then fee b else 0) := by
    intro b _
    by_cases hb : positive S b
    · by_cases htb : T b
      · simpa only [row, hb, ite_true, bill, B, htb, not_true, and_false, ite_false,
          Rat.add_zero, load] using self_load ht htb
      · simpa only [row, hb, ite_true, bill, B, htb, not_false_eq_true, and_self, load]
          using hf.1 b (hp.valid b hb) htb (forced_open hs ht hu b hb htb)
    · simp only [row, hb, ite_false, bill, B, false_and, zeros, Rat.add_zero]
      exact Rat.le_refl
  have hi := Rat.le_trans h (mono hc)
  rw [add, actual_cost] at hi
  apply Rat.le_trans hi
  apply Rat.add_le_add_left.mpr
  refine Rat.le_trans (mono ?_) he
  intro b _
  by_cases hb : B b <;> simp only [hb, ite_true, ite_false] <;> exact Rat.le_refl

#print axioms transfer

/-- All data in this threshold test are specified without a greedy predicate. -/
def Cert (n : Nat) (x : Rat) : Prop :=
  ∃ (T U : Nat → Prop) (fee : Nat → Rat) (E : Rat),
    Packing n T ∧ Closed n T U ∧ Budget n T U fee E ∧
    x + E ≤ total n (points n T)

theorem sound {n : Nat} {S : Nat → Prop} {x : Rat} (hs : Greedy n S)
    (h : Cert n x) : x ≤ greedyCost n S := by
  obtain ⟨_,_,_,_,ht,hu,hf,hx⟩ := h
  exact Rat.add_le_add_right.mp (Rat.le_trans hx (transfer hs ht hu hf))

theorem complete {n : Nat} {S : Nat → Prop} {x : Rat} (hs : Greedy n S)
    (h : x + 1 ≤ greedyCost n S) : Cert n x := by
  have hp := packed hs
  refine ⟨positive S, fun _ => False, fun _ => 0, 0, hp, closed_empty hs, ⟨?_,?_⟩, ?_⟩
  · intro _ _ _ hu; exact hu.elim
  · intro B _ _
    simp only [ite_self, zeros]
    exact Rat.le_refl
  · have ht := truncate hp
    rw [actual_cost] at ht
    rw [Rat.add_zero]
    exact Rat.add_le_add_right.mp (Rat.le_trans h ht)

def UniformCertificates : Prop :=
  ∀ C : Nat, ∃ N : Nat, ∀ n, N ≤ n → Cert n (C : Rat)

theorem divergence_iff_certificates : GreedyDivergence ↔ UniformCertificates := by
  constructor
  · intro h C
    obtain ⟨N,hN⟩ := h (C+1)
    refine ⟨N,fun n hn => complete (selected_greedy n) ?_⟩
    have ht : ((C+1 : Nat) : Rat) ≤ greedyCost n (selected n) :=
      hN n hn _ (selected_greedy n)
    rw [Rat.natCast_add] at ht
    exact ht
  · intro h C
    obtain ⟨N,hN⟩ := h C
    exact ⟨N,fun n hn _ hs => sound hs (hN n hn)⟩

/-- Arithmetic localization for the surviving off-diagonal comparisons. -/
theorem short_gap {n b d : Nat} (hd : d < n) (hs : Short n d) (hb : Hits n b d) :
    ∃ p k, Prime p ∧ p ∣ n-b ∧ p ∣ n-d ∧ d = b+p*k ∧
      0 < k ∧ k < p.log2 * (p.log2+1) := by
  obtain ⟨hlt,hc⟩ := hb
  have hex : ∃ p, Prime p ∧ p ∣ n-d ∧ p ∣ n-b := by
    apply Classical.byContradiction
    intro hn
    exact hc ((coprime_iff_no_common_prime (by omega : 0 < n-d)).mpr
      fun p hp hpd hpb => hn ⟨p,hp,hpd,hpb⟩)
  obtain ⟨p,hp,hpd,hpb⟩ := hex
  have hgap := Nat.dvd_sub hpb hpd
  rw [show n-b-(n-d) = d-b by omega] at hgap
  obtain ⟨k,hk⟩ := hgap
  refine ⟨p,k,hp,hpb,hpd,by omega,?_,?_⟩
  · by_cases e : k = 0
    · rw [e,Nat.mul_zero] at hk; omega
    · omega
  · have hi := hs p hp hpd
    unfold scale at hi
    rw [Nat.mul_assoc] at hi
    have hp2 := hp.1
    have hl := Nat.mul_le_mul_right (p.log2 * (p.log2+1))
      (Nat.log2_self_le (show p ≠ 0 by omega))
    exact Nat.lt_of_mul_lt_mul_left (a := p) (by omega)

#print axioms short_gap
#print axioms forced_open
#print axioms sound
#print axioms complete
#print axioms divergence_iff_certificates
end Erdos460.Packed
