module
public import Finite

@[expose] public section

open scoped BigOperators
namespace Erdos460.MaskDisagreement
open Erdos460

/-! Same-endpoint mask comparison. Coordinates are translates x=n-a;
larger x means earlier, and the anchor n is explicitly in each family.
The weight of the anchor is zero (Lean's 1/0=0). -/

def Conflict (P : ℕ → Prop) (x y : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ P p ∧ p ∣ x ∧ p ∣ y

def MaskGreedy (n : ℕ) (P : ℕ → Prop) (A : Finset ℕ) : Prop :=
  ∀ x : ℕ, x ∈ A ↔ 0 < x ∧ x ≤ n ∧
    ∀ y ∈ A, x < y → ¬ Conflict P x y

theorem anchor {n : ℕ} {P : ℕ → Prop} {A : Finset ℕ}
    (h : MaskGreedy n P A) (hn : 0 < n) : n ∈ A := by
  apply (h n).mpr
  refine ⟨hn, le_rfl, ?_⟩
  intro y hy hny
  have hy' := (h y).mp hy
  omega

theorem owner_unique {n p x y : ℕ} {P : ℕ → Prop} {A : Finset ℕ}
    (h : MaskGreedy n P A) (hp : p.Prime) (hP : P p)
    (hx : x ∈ A) (hy : y ∈ A) (hpx : p ∣ x) (hpy : p ∣ y) : x = y := by
  by_contra hne
  by_cases hxy : x < y
  · exact ((h x).mp hx).2.2 y hy hxy ⟨p,hp,hP,hpx,hpy⟩
  · exact ((h y).mp hy).2.2 x hx (by omega) ⟨p,hp,hP,hpy,hpx⟩

theorem reject_witness {n x : ℕ} {P : ℕ → Prop} {A : Finset ℕ}
    (h : MaskGreedy n P A) (hx : 0 < x) (hxn : x ≤ n) (hxA : x ∉ A) :
    ∃ y ∈ A, x < y ∧ Conflict P x y := by
  classical
  by_contra hno
  apply hxA
  apply (h x).mpr
  refine ⟨hx,hxn,?_⟩
  intro y hy hxy hc
  exact hno ⟨y,hy,hxy,hc⟩

/-- Exact bridge from the repository's anchored translated predicate. -/
theorem full_mask_of_greedy {n : ℕ} {A : Finset ℕ}
    (hn : 0 < n) (h : Greedy true n A) :
    MaskGreedy n (fun _ ↦ True) (insert n A) := by
  classical
  intro x
  constructor
  · intro hx
    rcases Finset.mem_insert.mp hx with rfl | hxA
    · refine ⟨hn,le_rfl,?_⟩
      intro y hy hny
      rcases Finset.mem_insert.mp hy with rfl | hyA
      · omega
      · have hyi := Finset.mem_Ico.mp (h.1.1 hyA)
        omega
    · have hi := Finset.mem_Ico.mp (h.1.1 hxA)
      refine ⟨by omega,hi.2.le,?_⟩
      intro y hy hxy hc
      obtain ⟨p,hp,_,hpx,hpy⟩ := hc
      have hcop : Nat.Coprime x y := by
        rcases Finset.mem_insert.mp hy with rfl | hyA
        · exact h.2.1 x hxA rfl
        · exact h.1.2 hxA hyA (ne_of_lt hxy)
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hpx,hpy⟩) hcop
  · rintro ⟨hx,hxn,hr⟩
    by_cases he : x = n
    · subst x
      exact Finset.mem_insert_self _ _
    apply Finset.mem_insert_of_mem
    apply h.2.2 x (Finset.mem_Ico.mpr (by omega))
    · intro _
      by_contra hc
      obtain ⟨p,hp,hpx,hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
      exact hr n (Finset.mem_insert_self _ _) (by omega) ⟨p,hp,trivial,hpx,hpn⟩
    · intro y hy hxy
      by_contra hc
      obtain ⟨p,hp,hpx,hpy⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
      exact hr y (Finset.mem_insert_of_mem hy) hxy ⟨p,hp,trivial,hpx,hpy⟩

/-- Both masks retain every prime through K, so strict positive-offset
prefixes agree through K, including the anchor. -/
theorem prefix_agree {n K : ℕ} {P Q : ℕ → Prop} {A B : Finset ℕ}
    (hA : MaskGreedy n Q A) (hB : MaskGreedy n P B)
    (hP : ∀ p, p.Prime → p ≤ K → P p)
    (hQ : ∀ p, p.Prime → p ≤ K → Q p) :
    ∀ d ≤ K, d < n → (n-d ∈ A ↔ n-d ∈ B) := by
  classical
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hdK hdn
    constructor
    · intro ha
      by_contra hb
      obtain ⟨y,hy,hxy,p,hp,_,hpx,hpy⟩ :=
        reject_witness hB (by omega : 0 < n-d) (by omega : n-d ≤ n) hb
      have hyn := ((hB y).mp hy).2.1
      have hgap := Nat.le_of_dvd (Nat.sub_pos_of_lt hxy) (Nat.dvd_sub hpy hpx)
      have hpk : p ≤ K := by omega
      have heq : n-(n-y) = y := by omega
      have hyA := (ih (n-y) (by omega) (by omega) (by omega)).mpr (by simpa only [heq] using hy)
      rw [heq] at hyA
      exact ((hA (n-d)).mp ha).2.2 y hyA hxy ⟨p,hp,hQ p hp hpk,hpx,hpy⟩
    · intro hb
      by_contra ha
      obtain ⟨y,hy,hxy,p,hp,_,hpx,hpy⟩ :=
        reject_witness hA (by omega : 0 < n-d) (by omega : n-d ≤ n) ha
      have hyn := ((hA y).mp hy).2.1
      have hgap := Nat.le_of_dvd (Nat.sub_pos_of_lt hxy) (Nat.dvd_sub hpy hpx)
      have hpk : p ≤ K := by omega
      have heq : n-(n-y) = y := by omega
      have hyB := (ih (n-y) (by omega) (by omega) (by omega)).mp (by simpa only [heq] using hy)
      rw [heq] at hyB
      exact ((hB (n-d)).mp hb).2.2 y hyB hxy ⟨p,hp,hP p hp hpk,hpx,hpy⟩

/-- A retained prime labels the later translate (smaller x) in a
cross-scan ownership disagreement. Orientation is not fixed. -/
def StableEdge (P : ℕ → Prop) (A B : Finset ℕ) (x p : ℕ) : Prop :=
  p.Prime ∧ P p ∧ ∃ y, x < y ∧ p ∣ x ∧ p ∣ y ∧
    ((x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A))

/-- One prime pays for at most one later disagreement, even across signs. -/
theorem stable_edge_unique {n p x z : ℕ} {P Q : ℕ → Prop} {A B : Finset ℕ}
    (hA : MaskGreedy n Q A) (hB : MaskGreedy n P B)
    (hPQ : ∀ p, P p → Q p)
    (hx : StableEdge P A B x p) (hz : StableEdge P A B z p) : x = z := by
  rcases hx with ⟨hp,hpP,y,hxy,hpx,hpy,ho⟩
  rcases hz with ⟨_,_,w,hzw,hpz,hpw,ho'⟩
  rcases ho with ⟨hxA,hyB⟩ | ⟨hxB,hyA⟩
  · rcases ho' with ⟨hzA,hwB⟩ | ⟨hzB,hwA⟩
    · exact owner_unique hA hp (hPQ p hpP) hxA hzA hpx hpz
    · have he := owner_unique hA hp (hPQ p hpP) hxA hwA hpx hpw
      have he' := owner_unique hB hp hpP hyB hzB hpy hpz
      omega
  · rcases ho' with ⟨hzA,hwB⟩ | ⟨hzB,hwA⟩
    · have he := owner_unique hB hp hpP hxB hwB hpx hpw
      have he' := owner_unique hA hp (hPQ p hpP) hyA hzA hpy hpz
      omega
    · exact owner_unique hB hp hpP hxB hzB hpx hpz

theorem stable_edge_gap {n p x : ℕ} {P Q : ℕ → Prop} {A B : Finset ℕ}
    (hA : MaskGreedy n Q A) (hB : MaskGreedy n P B)
    (h : StableEdge P A B x p) : p ≤ n-x := by
  rcases h with ⟨_,_,y,hxy,hpx,hpy,ho⟩
  have hyn : y ≤ n := by
    rcases ho with ⟨_,hy⟩ | ⟨_,hy⟩
    · exact ((hB y).mp hy).2.1
    · exact ((hA y).mp hy).2.1
  have hgap := Nat.le_of_dvd (Nat.sub_pos_of_lt hxy) (Nat.dvd_sub hpy hpx)
  omega

/-- An observable upper certificate U for actual owners controls the
only seed class: omitted-prime conflicts with an earlier member of U. -/
def Risk (P Q : ℕ → Prop) (U : Finset ℕ) (x : ℕ) : Prop :=
  ∃ y ∈ U, x < y ∧ ∃ p, p.Prime ∧ Q p ∧ ¬ P p ∧ p ∣ x ∧ p ∣ y

theorem unexplained_has_stable_edge {n x : ℕ} {P Q : ℕ → Prop}
    {A B U : Finset ℕ} (hA : MaskGreedy n Q A) (hB : MaskGreedy n P B)
    (hU : A ⊆ U)
    (hx : (x ∈ A ∧ x ∉ B) ∨ (x ∈ B ∧ x ∉ A ∧ ¬ Risk P Q U x)) :
    ∃ p, StableEdge P A B x p := by
  classical
  rcases hx with ⟨ha,hb⟩ | ⟨hb,ha,hsafe⟩
  · have hi := (hA x).mp ha
    obtain ⟨y,hy,hxy,p,hp,hpP,hpx,hpy⟩ := reject_witness hB hi.1 hi.2.1 hb
    exact ⟨p,hp,hpP,y,hxy,hpx,hpy,Or.inl ⟨ha,hy⟩⟩
  · have hi := (hB x).mp hb
    obtain ⟨y,hy,hxy,p,hp,hpQ,hpx,hpy⟩ := reject_witness hA hi.1 hi.2.1 ha
    have hpP : P p := by
      by_contra hnp
      exact hsafe ⟨y,hU hy,hxy,p,hp,hpQ,hnp,hpx,hpy⟩
    exact ⟨p,hp,hpP,y,hxy,hpx,hpy,Or.inr ⟨hb,hy⟩⟩

theorem disagreement_after_cutoff {n K x : ℕ} {P Q : ℕ → Prop}
    {A B : Finset ℕ} (hA : MaskGreedy n Q A) (hB : MaskGreedy n P B)
    (hP : ∀ p, p.Prime → p ≤ K → P p) (hQ : ∀ p, p.Prime → p ≤ K → Q p)
    (hx : (x ∈ A ∧ x ∉ B) ∨ (x ∈ B ∧ x ∉ A)) : K < n-x := by
  have hi : 0 < x ∧ x ≤ n := by
    rcases hx with ⟨ha,_⟩ | ⟨hb,_⟩
    · exact ⟨((hA x).mp ha).1,((hA x).mp ha).2.1⟩
    · exact ⟨((hB x).mp hb).1,((hB x).mp hb).2.1⟩
  by_contra hn
  have he := prefix_agree hA hB hP hQ (n-x) (by omega) (by omega)
  rw [show n-(n-x) = x by omega] at he
  rcases hx with ⟨ha,hb⟩ | ⟨hb,ha⟩
  · exact hb (he.mp ha)
  · exact ha (he.mpr hb)

noncomputable def cap (K p : ℕ) : ℝ := 1 / ((max (K+1) p : ℕ) : ℝ)

/-- General weighted injection: even if both orientations occur, no
retained label is charged twice. The p-dependent gap is preserved. -/
theorem stable_weight_budget {n K : ℕ} {P Q : ℕ → Prop} {A B E R : Finset ℕ}
    (hA : MaskGreedy n Q A) (hB : MaskGreedy n P B) (hPQ : ∀ p, P p → Q p)
    (hK : ∀ x ∈ E, K < n-x)
    (hE : ∀ x ∈ E, ∃ p ∈ R, StableEdge P A B x p) :
    weight n E ≤ ∑ p ∈ R, cap K p := by
  classical
  let f : ℕ → ℕ := fun x ↦ if hx : x ∈ E then Classical.choose (hE x hx) else 0
  have hf : ∀ x ∈ E, f x ∈ R ∧ StableEdge P A B x (f x) := by
    intro x hx
    simpa [f,hx] using Classical.choose_spec (hE x hx)
  have hinj : Set.InjOn f (↑E : Set ℕ) := by
    intro x hx y hy he
    change x ∈ E at hx
    change y ∈ E at hy
    have hx' := (hf x hx).2
    have hy' := (hf y hy).2
    rw [← he] at hy'
    exact stable_edge_unique hA hB hPQ hx' hy'
  have hsub : E.image f ⊆ R := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    exact (hf x hx).1
  unfold weight
  calc
    _ ≤ ∑ x ∈ E, cap K (f x) := by
      apply Finset.sum_le_sum
      intro x hx
      have hg := stable_edge_gap hA hB (hf x hx).2
      have hk := hK x hx
      have hd : max (K+1) (f x) ≤ n-x := max_le_iff.mpr ⟨by omega,hg⟩
      have hpos : 0 < max (K+1) (f x) :=
        lt_of_lt_of_le (by omega) (le_max_left _ _)
      unfold cap
      apply one_div_le_one_div_of_le
      · exact_mod_cast hpos
      · exact_mod_cast hd
    _ = ∑ p ∈ E.image f, cap K p := (Finset.sum_image hinj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by unfold cap; positivity)

noncomputable def unexplained (P Q : ℕ → Prop) (U A B : Finset ℕ) : Finset ℕ := by
  classical
  exact (A \ B) ∪ ((B \ A).filter (fun x ↦ ¬ Risk P Q U x))

/-- Exact simultaneous error budget on the same endpoint. -/
theorem unexplained_budget {n K : ℕ} {P Q : ℕ → Prop} {A B U R : Finset ℕ}
    (hA : MaskGreedy n Q A) (hB : MaskGreedy n P B) (hPQ : ∀ p, P p → Q p)
    (hsmall : ∀ p, p.Prime → p ≤ K → P p)
    (hU : A ⊆ U) (hR : ∀ p, p.Prime → P p → p ∈ R) :
    weight n (unexplained P Q U A B) ≤ ∑ p ∈ R, cap K p := by
  classical
  have hx : ∀ x ∈ unexplained P Q U A B,
      (x ∈ A ∧ x ∉ B) ∨ (x ∈ B ∧ x ∉ A ∧ ¬ Risk P Q U x) := by
    intro x hx
    rcases Finset.mem_union.mp hx with ha | hb
    · exact Or.inl (Finset.mem_sdiff.mp ha)
    · obtain ⟨hd,hsafe⟩ := Finset.mem_filter.mp hb
      exact Or.inr ⟨(Finset.mem_sdiff.mp hd).1,(Finset.mem_sdiff.mp hd).2,hsafe⟩
  apply stable_weight_budget hA hB hPQ
  · intro x hmem
    apply disagreement_after_cutoff hA hB hsmall (fun p hp hpK ↦ hPQ p (hsmall p hp hpK))
    rcases hx x hmem with ha | ⟨hb,ha,_⟩
    · exact Or.inl ha
    · exact Or.inr ⟨hb,ha⟩
  · intro x hmem
    obtain ⟨p,hp⟩ := unexplained_has_stable_edge hA hB hU (hx x hmem)
    exact ⟨p,hR p hp.1 hp.2.1,hp⟩

private theorem weight_mono {n : ℕ} {A B : Finset ℕ} (h : A ⊆ B) :
    weight n A ≤ weight n B := by
  unfold weight
  exact Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ ↦ by positivity)

private theorem weight_le_add_diff (n : ℕ) (A B : Finset ℕ) :
    weight n A ≤ weight n B + weight n (A \ B) := by
  classical
  have hsub : A ∩ B ⊆ A := fun _ hx ↦ (Finset.mem_inter.mp hx).1
  have hsplit : weight n (A \ (A ∩ B)) + weight n (A ∩ B) = weight n A := by
    unfold weight
    exact Finset.sum_sdiff hsub
  have he : A \ (A ∩ B) = A \ B := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  rw [he] at hsplit
  have hle := weight_mono (n := n) (show A ∩ B ⊆ B from fun _ hx ↦ (Finset.mem_inter.mp hx).2)
  linarith

noncomputable def risky (P Q : ℕ → Prop) (U B : Finset ℕ) : Finset ℕ := by
  classical
  exact B.filter (Risk P Q U)

/-- Mask transfer with a computable risk upper envelope U. Neither
the upper nor lower weight is evaluated at a different endpoint. -/
theorem masked_sandwich {n K : ℕ} {P Q : ℕ → Prop} {A B U R : Finset ℕ}
    (hA : MaskGreedy n Q A) (hB : MaskGreedy n P B) (hPQ : ∀ p, P p → Q p)
    (hsmall : ∀ p, p.Prime → p ≤ K → P p)
    (hU : A ⊆ U) (hR : ∀ p, p.Prime → P p → p ∈ R) :
    weight n B - weight n (risky P Q U B) - (∑ p ∈ R, cap K p) ≤ weight n A ∧
    weight n A ≤ weight n B + (∑ p ∈ R, cap K p) := by
  classical
  let D := risky P Q U B
  let E := unexplained P Q U A B
  have hD : D ⊆ B := Finset.filter_subset _ _
  have he := unexplained_budget hA hB hPQ hsmall hU hR
  change weight n E ≤ _ at he
  have hg : A \ B ⊆ E := by
    intro x hx
    exact Finset.mem_union.mpr (Or.inl hx)
  have hl : (B \ D) \ A ⊆ E := by
    intro x hx
    obtain ⟨hbD,hnA⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hb,hnD⟩ := Finset.mem_sdiff.mp hbD
    have hs : ¬ Risk P Q U x := fun hr ↦ hnD (Finset.mem_filter.mpr ⟨hb,hr⟩)
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hb,hnA⟩,hs⟩))
  have hu := weight_le_add_diff n A B
  have hd := weight_le_add_diff n (B \ D) A
  have hs : weight n (B \ D) + weight n D = weight n B := by
    unfold weight
    exact Finset.sum_sdiff hD
  have hgW := weight_mono (n := n) hg
  have hlW := weight_mono (n := n) hl
  change weight n B - weight n D - _ ≤ weight n A ∧ _
  constructor <;> linarith

/-- Numerical constant-cap specialization: the cutoff prime inventory
can be supplied as a finite set, independently of any prime number theorem. -/
theorem budget_le_card (K : ℕ) (R : Finset ℕ) :
    (∑ p ∈ R, cap K p) ≤ (R.card : ℝ) / ((K+1 : ℕ) : ℝ) := by
  calc
    _ ≤ ∑ _p ∈ R, 1 / ((K+1 : ℕ) : ℝ) := by
      apply Finset.sum_le_sum
      intro p _
      unfold cap
      apply one_div_le_one_div_of_le
      · positivity
      · exact_mod_cast le_max_left (K+1) p
    _ = _ := by simp [div_eq_mul_inv,nsmul_eq_mul]

def full20 : Finset ℕ := {20,19,17,13,11,9,7,1}
def mask20 : Finset ℕ := {20,19,17,15,13,11,7,5,1}

/-- Concrete opposite-owner transfer: prime 3 moves from offset 5
to offset 11. The independent replay certifies both genuine scans. -/
theorem fixture_gain : StableEdge (fun p ↦ p ≤ 3) full20 mask20 9 3 ∧
    9 ∉ mask20 := by
  refine ⟨⟨by decide,by decide,15,by decide,by decide,by decide,Or.inl ⟨by decide,by decide⟩⟩,by decide⟩

#print axioms anchor
#print axioms owner_unique
#print axioms reject_witness
#print axioms full_mask_of_greedy
#print axioms prefix_agree
#print axioms stable_edge_unique
#print axioms stable_edge_gap
#print axioms unexplained_has_stable_edge
#print axioms disagreement_after_cutoff
#print axioms stable_weight_budget
#print axioms unexplained_budget
#print axioms masked_sandwich
#print axioms budget_le_card
#print axioms fixture_gain

end Erdos460.MaskDisagreement
