import ExactQuestions
set_option autoImplicit false
set_option warningAsError true

namespace Erdos460.DeadlineMass
open Erdos460.Acquisition
open Erdos460.ExactQuestions

/-- Any listed reciprocal contributes at most the entire nonnegative sum. -/
theorem recip_le_harmonic_member {a : Nat} {xs : List Nat}
    (ha : a ∈ xs) : recip a ≤ harmonic xs := by
  induction xs with
  | nil => simp at ha
  | cons b bs ih =>
    rcases List.mem_cons.mp ha with he | ht
    · subst b
      change recip a ≤ recip a + harmonic bs
      have hh : recip a + 0 ≤ recip a + harmonic bs :=
        Rat.add_le_add_left.mpr (harmonic_nonnegative bs)
      simpa only [Rat.add_zero] using hh
    · change recip a ≤ recip b + harmonic bs
      have hz : harmonic bs ≤ recip b + harmonic bs := by
        have hh : 0 + harmonic bs ≤ recip b + harmonic bs :=
          Rat.add_le_add_right.mpr (recip_nonnegative b)
        simpa only [Rat.zero_add] using hh
      exact Rat.le_trans (ih ht) hz

theorem recip_le_filterWeight {n a : Nat} {P : Nat → Prop}
    (ha : 0 < a) (han : a < n) (hP : P a) :
    recip a ≤ filterWeight n P := by
  classical
  unfold filterWeight
  apply recip_le_harmonic_member
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr han,?_⟩
  simp only [decide_eq_true_eq]
  exact ⟨ha,hP⟩

/-- A deadline support disjoint from already certified rows supplies
its full reciprocal credit, without identifying the selected owner. -/
theorem support_mass_bonus {n D : Nat} (P B : Nat → Prop)
    (hP : ∀ d, 0 < d → d < n → P d → selected n d)
    (hB : ∃ a, 0 < a ∧ a < n ∧ selected n a ∧ B a ∧ a ≤ D)
    (hdis : ∀ d, P d → ¬ B d) :
    filterWeight n P + recip D ≤ S n := by
  classical
  obtain ⟨a,ha,han,has,haB,haD⟩ := hB
  have hb : recip D ≤ filterWeight n (fun d => selected n d ∧ B d) :=
    Rat.le_trans (recip_decreasing ha haD) (recip_le_filterWeight ha han ⟨has,haB⟩)
  have hs : filterWeight n P +
      filterWeight n (fun d => selected n d ∧ B d) ≤ S n := by
    unfold filterWeight S greedyCost greedySupport
    rw [harmonic_filter_partition _ _ _ (by
      intro d _ hh
      simp only [decide_eq_true_eq] at hh
      have hnB := hdis d hh.2
      simp [hnB])]
    apply harmonic_filter_le
    intro d hd hh
    simp only [Bool.or_eq_true,decide_eq_true_eq] at hh
    rcases hh with hp | hb
    · exact decide_eq_true ⟨hp.1,hP d hp.1 (List.mem_range.mp hd) hp.2⟩
    · exact decide_eq_true ⟨hb.1,hb.2.1⟩
  exact Rat.le_trans (Rat.add_le_add_left.mpr hb) hs

/-- A finite support certificate is independent of which row is selected. -/
structure Ticket where
  deadline : Nat
  support : Nat → Prop

def Ticket.Valid (n : Nat) (t : Ticket) : Prop :=
  ∃ a, 0 < a ∧ a < n ∧ selected n a ∧ t.support a ∧ a ≤ t.deadline

def Ticket.Disjoint (t u : Ticket) : Prop :=
  ∀ a, t.support a → ¬ u.support a

def FamilySupport (ts : List Ticket) (a : Nat) : Prop :=
  ∃ t, t ∈ ts ∧ t.support a

theorem familySupport_cons (t : Ticket) (ts : List Ticket) (a : Nat) :
    FamilySupport (t::ts) a ↔ t.support a ∨ FamilySupport ts a := by
  constructor
  · rintro ⟨u,hu,ha⟩
    rcases List.mem_cons.mp hu with he | ht
    · subst u
      exact Or.inl ha
    · exact Or.inr ⟨u,ht,ha⟩
  · rintro (ha | ⟨u,hu,ha⟩)
    · exact ⟨t,by simp,ha⟩
    · exact ⟨u,List.mem_cons_of_mem t hu,ha⟩

noncomputable def familyMass (n : Nat) (ts : List Ticket) : Rat :=
  filterWeight n (fun a => selected n a ∧ FamilySupport ts a)

def familyCredit (ts : List Ticket) : Rat := harmonic (ts.map Ticket.deadline)

theorem family_mass_cons {n : Nat} {t : Ticket} {ts : List Ticket}
    (hd : ∀ u ∈ ts, t.Disjoint u) :
    familyMass n (t::ts) =
      filterWeight n (fun a => selected n a ∧ t.support a) + familyMass n ts := by
  classical
  unfold familyMass filterWeight
  rw [harmonic_filter_partition _ _ _ (by
    intro a _ ha
    simp only [decide_eq_true_eq] at ha
    have hrest : ¬ FamilySupport ts a := by
      rintro ⟨u,hu,haU⟩
      exact hd u hu a ha.2.2 haU
    simp [hrest])]
  congr 1
  apply List.filter_congr
  intro a _
  dsimp only
  have hcons := familySupport_cons t ts a
  by_cases hp : 0 < a
  <;> by_cases hs : selected n a
  <;> by_cases ht : t.support a
  <;> by_cases hu : FamilySupport ts a
  <;> simp_all

theorem family_credit_le_mass {n : Nat} (ts : List Ticket)
    (hv : ∀ t ∈ ts, t.Valid n) (hd : ts.Pairwise Ticket.Disjoint) :
    familyCredit ts ≤ familyMass n ts := by
  induction ts with
  | nil =>
    change 0 ≤ familyMass n []
    unfold familyMass filterWeight
    exact harmonic_nonnegative _
  | cons t ts ih =>
    obtain ⟨hh,ht⟩ := List.pairwise_cons.mp hd
    have hi := ih (fun u hu => hv u (List.mem_cons_of_mem t hu)) ht
    obtain ⟨a,ha,han,has,haT,haD⟩ := hv t (by simp)
    have hp : recip t.deadline ≤ filterWeight n (fun d => selected n d ∧ t.support d) :=
      Rat.le_trans (recip_decreasing ha haD) (recip_le_filterWeight ha han ⟨has,haT⟩)
    change recip t.deadline + familyCredit ts ≤ familyMass n (t::ts)
    rw [family_mass_cons hh]
    exact Rat.le_trans (Rat.add_le_add_right.mpr hp) (Rat.add_le_add_left.mpr hi)

/-- Pairwise-disjoint deadline supports give additive rational mass.
There is one charge per support and no identification of its chosen owner. -/
theorem disjoint_family_mass_bound {n : Nat} (ts : List Ticket)
    (hv : ∀ t ∈ ts, t.Valid n) (hd : ts.Pairwise Ticket.Disjoint) :
    familyCredit ts ≤ S n := by
  apply Rat.le_trans (family_credit_le_mass ts hv hd)
  classical
  unfold familyMass filterWeight S greedyCost greedySupport
  apply harmonic_filter_le
  intro d _ hh
  simp only [decide_eq_true_eq] at hh
  exact decide_eq_true ⟨hh.1,hh.2.1⟩

/-- The support credits and any disjoint certified lower term combine
at the same endpoint, with no averaging or change of sequence. -/
theorem disjoint_family_bonus {n : Nat} (P : Nat → Prop) (ts : List Ticket)
    (hP : ∀ d, 0 < d → d < n → P d → selected n d)
    (hv : ∀ t ∈ ts, t.Valid n) (hd : ts.Pairwise Ticket.Disjoint)
    (hdis : ∀ t ∈ ts, ∀ d, P d → ¬ t.support d) :
    filterWeight n P + familyCredit ts ≤ S n := by
  have hc := family_credit_le_mass ts hv hd
  apply Rat.le_trans (Rat.add_le_add_left.mpr hc)
  classical
  unfold familyMass filterWeight S greedyCost greedySupport
  rw [harmonic_filter_partition _ _ _ (by
    intro d _ hh
    simp only [decide_eq_true_eq] at hh
    have hrest : ¬ FamilySupport ts d := by
      rintro ⟨t,ht,hd⟩
      exact hdis t ht d hh.2 hd
    simp [hrest])]
  apply harmonic_filter_le
  intro d hdn hh
  simp only [Bool.or_eq_true,decide_eq_true_eq] at hh
  rcases hh with hp | ht
  · exact decide_eq_true ⟨hp.1,hP d hp.1 (List.mem_range.mp hdn) hp.2⟩
  · exact decide_eq_true ⟨ht.1,ht.2.1⟩

#print axioms recip_le_harmonic_member
#print axioms support_mass_bonus
#print axioms family_credit_le_mass
#print axioms disjoint_family_mass_bound
#print axioms disjoint_family_bonus

end Erdos460.DeadlineMass
