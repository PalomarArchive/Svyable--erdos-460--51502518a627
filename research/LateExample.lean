import research.LateCuts

namespace Erdos460.Packed.Reuse.Cut.Example
open Erdos460.Acquisition
open Classical

def N := 17209
def history : List Nat :=
  [0,1,2,6,8,12,14,18,20,26,30,32,36,38,42,48,50,56,68,72,78,86,92,96,98,102,110,116,120]

def rows : List Nat := [24,44,54,60,66,74,80,84,104,108,122,126]

def conflict (a d : Nat) : Bool :=
  decide (a < d) && !(Nat.gcd (N-d) (N-a) == 1)

def blockers (d : Nat) := history.filter (fun a => conflict a d)

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem checked_scan :
    (List.range 131).all (fun d => history.contains d == (blockers d).isEmpty) = true := by
  decide +kernel

theorem conflict_iff (a d : Nat) : conflict a d = true ↔ Hits N a d := by
  simp [conflict,Hits,Nat.Coprime]

theorem history_iff {S : SetN} (hs : Greedy N S) (d : Nat) (hd : d < 131) :
    S d ↔ d ∈ history := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    have h := List.all_eq_true.mp checked_scan d (List.mem_range.mpr hd)
    have he : d ∈ history ↔ blockers d = [] := by
      have hh := eq_of_beq h
      rw [← List.contains_iff_mem,hh,List.isEmpty_iff]
    rw [he]
    constructor
    · intro hsd
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro a ha
      obtain ⟨hm,hc⟩ := List.mem_filter.mp ha
      have ha' := (conflict_iff a d).mp hc
      exact ha'.2 (((hs d).mp hsd).2 a ha'.1
        ((ih a ha'.1 (Nat.lt_trans ha'.1 hd)).mpr hm))
    · intro hem
      apply (hs d).mpr
      refine ⟨Nat.lt_trans hd (by decide),?_⟩
      intro a ha hg
      apply Classical.byContradiction
      intro hc
      have hm : a ∈ blockers d := List.mem_filter.mpr
        ⟨(ih a ha (Nat.lt_trans ha hd)).mp hg,(conflict_iff a d).mpr ⟨ha,hc⟩⟩
      rw [hem] at hm
      contradiction

theorem table :
    rows.all (fun d => decide (0 < d ∧ d < 131 ∧ d*d < N) &&
      (Nat.gcd (N-d) N == 1) &&
      (List.range 6).all (fun q => decide (q ≤ 1 ∨ d ≤ q^3 ∨ ¬ q ∣ N-d)) &&
      !(blockers d).isEmpty &&
      (blockers d).all (fun a => a == 14 || a == 38)) = true := by decide +kernel

theorem actual_rows {S : SetN} (hs : Greedy N S) {d : Nat} (hd : d ∈ rows) :
    d*d < N ∧ late N S d ∧
    ∀ a, edge N S a d ↔ a ∈ blockers d := by
  have h := List.all_eq_true.mp table d hd
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨hd0,hd1,hd2⟩,hcop⟩,hr⟩,hne⟩,howners⟩ := h
  have hdN := Nat.lt_trans hd1 (show 131 < N by decide)
  have only : ∀ a ∈ blockers d, a = 14 ∨ a = 38 := by
    simpa using howners
  have he : ∀ a, edge N S a d ↔ a ∈ blockers d := by
    intro a
    constructor
    · rintro ⟨ha,hh⟩
      exact List.mem_filter.mpr ⟨(history_iff hs a (Nat.lt_trans hh.1 hd1)).mp ha.2,
        (conflict_iff a d).mpr hh⟩
    · intro hm
      have := only a hm
      obtain ⟨ha,hc⟩ := List.mem_filter.mp hm
      have hh := (conflict_iff a d).mp hc
      exact ⟨⟨by omega,(history_iff hs a (Nat.lt_trans hh.1 hd1)).mpr ha⟩,hh⟩
  obtain ⟨a,ha⟩ : ∃ a, a ∈ blockers d := by
    cases h : blockers d with
    | nil => simp [h] at hne
    | cons b bs => exact ⟨b,by simp⟩
  obtain ⟨hg,hlt,hbad⟩ := (he a).mpr ha
  have ex : ∃ p, Prime p ∧ p ∣ N-d ∧ p ∣ N-a := by
    apply Classical.byContradiction
    intro hno
    exact hbad ((coprime_iff_no_common_prime (Nat.sub_pos_of_lt hdN)).mpr
      fun p hp hpd hpa => hno ⟨p,hp,hpd,hpa⟩)
  obtain ⟨p,hp,hpd,hpa⟩ := ex
  refine ⟨hd2,⟨⟨⟨hd0,hdN,hcop⟩,?_⟩,?_,⟨a,p,hg,hlt,⟨hp,hpa⟩,hpd⟩,?_⟩,he⟩
  · intro q hq hqd
    by_cases hq6 : q < 6
    · have hv := List.all_eq_true.mp hr q (List.mem_range.mpr hq6)
      have ht := of_decide_eq_true hv
      exact (ht.resolve_left (Nat.not_le.mpr hq.1)).resolve_right (fun hh => hh hqd)
    · exact Nat.le_trans (show d ≤ 6^3 by omega) (Nat.pow_le_pow_left (by omega) 3)
  · intro hsd
    exact hbad (((hs d).mp hsd).2 a hlt hg.2)
  · intro b q hb hbd hq hqd
    have hm := only b ((he b).mp ⟨hb,hbd,Nat.not_coprime_of_dvd_of_dvd hq.1.1 hqd hq.2⟩)
    have hgap := Nat.dvd_sub hq.2 hqd
    rw [show N-b-(N-d) = d-b by omega] at hgap
    have := Nat.le_of_dvd (show 0 < d-b by omega) hgap
    rw [show N.log2 = 14 by decide]
    omega

def trial (p : Nat) := decide (1 < p) &&
  (List.range (p+1)).all (fun q => decide (q ∣ p → q = 1 ∨ q = p))

theorem trial_ok {p : Nat} (h : trial p = true) : Prime p := by
  simp only [trial,Bool.and_eq_true] at h
  obtain ⟨hp,ht⟩ := h
  have h1 : 1 < p := of_decide_eq_true hp
  refine ⟨h1,?_⟩
  intro q hq
  have hle := Nat.le_of_dvd (show 0 < p by omega) hq
  have hq' := List.all_eq_true.mp ht q (List.mem_range.mpr (by omega))
  exact (of_decide_eq_true hq') hq

theorem strip {p q m : Nat} (hp : Prime p) (hq : Prime q) (hne : p ≠ q)
    (h : p ∣ q*m) : p ∣ m := by
  have hc : Nat.Coprime p q := by
    apply (coprime_iff_no_common_prime (show 0 < p by have := hp.1; omega)).mpr
    intro r hr hrp hrq
    have := hp.2 r hrp
    have := hq.2 r hrq
    have := hr.1
    omega
  exact hc.dvd_of_dvd_mul_left h

def atom (p d : Nat) : Rat := if d = p then toll p else 0

theorem atom_total {p : Nat} (hp : p < N) : total N (atom p) = toll p := by
  rw [single hp (by intro i _ hi; simp [atom,hi])]
  simp [atom]

theorem triple {S : SetN} {a p q r : Nat} (ha : positive S a)
    (hp : Prime p) (hq : Prime q) (hr : Prime r)
    (h1 : p < q) (h2 : q < r) (h3 : r < N) (he : N-a = p*(q*r)) :
    price N 1 S a = w a + (toll p + (toll q + toll r)) := by
  have hn : ∀ i, Prime i ∧ i ∣ N-a ↔ i = p ∨ i = q ∨ i = r := by
    intro i
    rw [he]
    constructor
    · rintro ⟨hi,hv⟩
      by_cases hip : i = p
      · exact Or.inl hip
      by_cases hiq : i = q
      · exact Or.inr (Or.inl hiq)
      have hv' := strip hi hq hiq (strip hi hp hip hv)
      exact Or.inr (Or.inr ((hr.2 i hv').resolve_left (by have := hi.1; omega)))
    · rintro (rfl|rfl|rfl)
      · exact ⟨hp,Nat.dvd_mul_right _ _⟩
      · exact ⟨hq,Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_left _ _)⟩
      · exact ⟨hr,Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_left _ _)⟩
  have ht : total N (tax N (positive S) a) =
      total N (fun i => atom p i + (atom q i + atom r i)) := by
    apply eqsum
    intro i _
    simp only [tax,ha,true_and,hn,atom]
    split <;> split <;> split <;> split <;> simp_all [Rat.zero_add,Rat.add_zero] <;> omega
  rw [add,add,atom_total (show p < N by omega),atom_total (show q < N by omega),
    atom_total h3] at ht
  rw [price,ht,bill,ite_eq_left ha,show ((1:Nat):Rat) = 1 by rfl,Rat.one_mul]

def loadOn (A : List Nat) : Rat :=
  ((rows.filter (fun d => (blockers d).any (fun a => A.contains a))).map w).sum

theorem singleton_failure {S : SetN} (hs : Greedy N S) :
    price N 1 S 14 ≤ loadOn [14] ∧ price N 1 S 38 ≤ loadOn [38] ∧
    loadOn [14,38] < price N 1 S 14 + price N 1 S 38 := by
  have h14 : positive S 14 := ⟨by decide,(history_iff hs _ (by decide)).mpr (by decide)⟩
  have h38 : positive S 38 := ⟨by decide,(history_iff hs _ (by decide)).mpr (by decide)⟩
  rw [triple (p := 5) (q := 19) (r := 181) h14 (trial_ok (by decide +kernel))
      (trial_ok (by decide +kernel)) (trial_ok (by decide +kernel))
      (by decide) (by decide) (by decide) (by decide),
    triple (p := 7) (q := 11) (r := 223) h38 (trial_ok (by decide +kernel))
      (trial_ok (by decide +kernel)) (trial_ok (by decide +kernel))
      (by decide) (by decide) (by decide) (by decide)]
  decide +kernel

#print axioms checked_scan
#print axioms history_iff
#print axioms actual_rows
#print axioms singleton_failure
end Erdos460.Packed.Reuse.Cut.Example
