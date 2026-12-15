import AcquisitionFixedPoint

/-! Affine residues with moving exceptional primes. All selections refer
to the actual strict anchored history. No analytic import. -/
namespace Erdos460.Acquisition.Affine
open Classical

/-- Candidate centre (v-u)/b. Use natural arithmetic on both sides. -/
structure Line where
  b : Nat
  u : Nat
  v : Nat
  pos : 0 < b

def val (L : Line) (d : Nat) := L.b*d + L.u

def Miss (L : Line) (n q : Nat) : Prop :=
  Prime q ∧ ¬ q ∣ val L n - L.v

def RootFree (L : Line) (S : Nat → Prop) : Prop :=
  ∀ e, S e → val L e ≠ L.v

/-- Doubling is permitted only at a parity defect. -/
def Row (L : Line) (n D p d : Nat) : Prop :=
  Prime p ∧ 2<p ∧ L.u<p ∧ L.v<p ∧ d≤D ∧
  (val L d = L.v+p ∨ (Miss L n 2 ∧ val L d = L.v+2*p))

def Hit (L : Line) (n d q : Nat) : Prop :=
  Miss L n q ∧ q≤d ∧ q ∣ n-d

def Paid (L : Line) (S : Nat → Prop) (p e : Nat) : Prop :=
  S e ∧ 0<e ∧ (val L e = L.v+p ∨ val L e = L.v+2*p)

theorem val_gap (L : Line) {x y : Nat} (hle : x≤y) :
    val L y = val L x + L.b*(y-x) := by
  unfold val
  rw [Nat.mul_sub]
  have := Nat.mul_le_mul_left L.b hle
  omega

theorem aligned (L : Line) {n d q : Nat} (hd : d≤n) (h : L.v≤val L d)
    (hq : q ∣ n-d) : q ∣ val L n - L.v ↔ q ∣ val L d - L.v := by
  have hb := Nat.dvd_trans hq (Nat.dvd_mul_left (n-d) L.b)
  rw [val_gap L hd, show val L d + L.b*(n-d)-L.v =
    (val L d-L.v)+L.b*(n-d) by omega]
  exact (Nat.dvd_add_iff_left hb).symm

theorem prime_cancel_two {p q : Nat} (hp : Prime p) (hq : Prime q)
    (hne : q≠2) (h : q ∣ 2*p) : q=p := by
  have hc : Nat.Coprime q 2 := by
    apply (coprime_iff_no_common_prime (by have := hq.1; omega : 0<q)).mpr
    intro r hr hrq hr2
    have := Nat.le_of_dvd (by decide : 0<2) hr2
    have := hr.1
    rcases hq.2 r hrq with h | h <;> omega
  exact (hp.2 q (hc.dvd_of_dvd_mul_left h)).resolve_left (by have := hq.1; omega)

/-- Any common prime with an earlier selection either is an exceptional
hit or equals the row's own source prime. -/
theorem blocker {L : Line} {n D p d q : Nat} (hD : D<n)
    (hr : Row L n D p d) (hq : Prime q) (hle : q≤d) (hqd : q ∣ n-d) :
    Hit L n d q ∨ q=p := by
  obtain ⟨hp,_,_,_,hd,he⟩ := hr
  by_cases hm : q ∣ val L n - L.v
  · right
    have h := (aligned L (by omega : d≤n) (by rcases he with h|⟨_,h⟩ <;> omega) hqd).mp hm
    rcases he with he | ⟨ht,he⟩
    · rw [he,Nat.add_sub_cancel_left] at h
      exact (hp.2 q h).resolve_left (by have := hq.1; omega)
    · rw [he,Nat.add_sub_cancel_left] at h
      exact prime_cancel_two hp hq (by intro h2; subst q; exact ht.2 hm) h
  · exact Or.inl ⟨⟨hq,hm⟩,hle,hqd⟩

theorem earlier {n d : Nat} {S : Nat → Prop} (g : Greedy n S)
    (hd : d<n) (h : ¬ S d) :
    ∃ e q, S e ∧ e<d ∧ Prime q ∧ q ∣ n-d ∧ q ∣ d-e := by
  by_cases he : ∃ e q, S e ∧ e<d ∧ Prime q ∧ q ∣ n-d ∧ q ∣ d-e
  · exact he
  exfalso
  apply h
  refine (g d).mpr ⟨hd,?_⟩
  intro e he' hse
  apply (coprime_iff_no_common_prime (by omega : 0<n-d)).mpr
  intro q hq hqd hqe
  have hgap := Nat.dvd_sub hqe hqd
  rw [show n-e-(n-d)=d-e by omega] at hgap
  exact he ⟨e,q,hse,he',hq,hqd,hgap⟩

/-- Either a concrete exceptional divisor hits the row, or a selected
offset at or before d pays. In the latter case the index is one or two. -/
theorem owner_or_hit {L : Line} {n D p d : Nat} {S : Nat → Prop}
    (g : Greedy n S) (hf : RootFree L S) (hD : D<n) (hr : Row L n D p d) :
    (∃ e, e≤d ∧ Paid L S p e) ∨ ∃ q, Hit L n d q := by
  have hd := hr.2.2.2.2.1
  have hu := hr.2.2.1
  have hv := hr.2.2.2.1
  have he : val L d = L.v+p ∨ val L d = L.v+2*p :=
    hr.2.2.2.2.2.imp_right And.right
  by_cases hsd : S d
  · have hd0 : d≠0 := by intro h; subst d; simp [val] at he; omega
    exact Or.inl ⟨d,Nat.le_refl _,hsd,by omega,he⟩
  obtain ⟨e,q,hse,hed,hq,hqd,hgap⟩ := earlier g (by omega : d<n) hsd
  have hle := Nat.le_of_dvd (by omega : 0<d-e) hgap
  rcases blocker hD hr hq (by omega) hqd with hit | rfl
  · exact Or.inr ⟨q,hit⟩
  have hdiv := Nat.dvd_trans hgap (Nat.dvd_mul_left (d-e) L.b)
  obtain ⟨k,hk⟩ := hdiv
  have hb := Nat.mul_pos L.pos (by omega : 0<d-e)
  have hval := val_gap L (by omega : e≤d)
  have hf' := hf e hse
  have hk1 : k=1 := by
    have hk3 : k<3 := by
      by_cases h : 3≤k
      · have := Nat.mul_le_mul_left q h
        omega
      · omega
    have : k=0 ∨ k=1 ∨ k=2 := by omega
    rcases this with rfl|rfl|rfl <;> simp only [Nat.mul_zero, Nat.mul_one, Nat.mul_two] at hk <;> omega
  subst k
  rw [Nat.mul_one] at hk
  have hv' : val L e = L.v+q := by omega
  have he0 : e≠0 := by intro h; subst e; simp [val] at hv'; omega
  exact Or.inl ⟨e,by omega,hse,by omega,Or.inl hv'⟩

theorem odd_prime {p : Nat} (h : Prime p) (hp : 2<p) : ¬2 ∣ p := by
  intro hd
  rcases h.2 2 hd with h2 | h2 <;> omega

theorem source_unique {L : Line} {S : Nat → Prop} {p q e : Nat}
    (hp : Prime p) (hp2 : 2<p) (hq : Prime q) (hq2 : 2<q)
    (he : Paid L S p e) (he' : Paid L S q e) : p=q := by
  have := odd_prime hp hp2
  have := odd_prime hq hq2
  rcases he.2.2 with h|h <;> rcases he'.2.2 with h'|h' <;> omega

/-- Converse at a selected integer centre. Every prime in a positive
gap to another selection must be exceptional. -/
theorem selected_root {n s d q : Nat} {S : Nat → Prop}
    (g : Greedy n S) (hs : S s) (hd : S d)
    (hlt : s<d) (hq : Prime q) (hgap : q ∣ d-s) :
    ¬ q ∣ n-s := by
  have hdn := ((g d).mp hd).1
  intro hq1
  have hq2 := Nat.dvd_sub hq1 hgap
  rw [show n-s-(d-s)=n-d by omega] at hq2
  exact Nat.not_coprime_of_dvd_of_dvd hq.1 hq1 hq2 (greedy_pairwise g hs hd (by omega))

#print axioms val_gap
#print axioms aligned
#print axioms prime_cancel_two
#print axioms blocker
#print axioms earlier
#print axioms owner_or_hit
#print axioms odd_prime
#print axioms source_unique
#print axioms selected_root
end Erdos460.Acquisition.Affine
