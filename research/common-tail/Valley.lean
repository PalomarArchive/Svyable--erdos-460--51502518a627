import CommonTail

namespace Erdos460.Acquisition.CommonTail
open Classical

/-- A+1 is divisible by every prime up to Y. -/
def Wheel (A Y : Nat) : Prop := ∀ p, Prime p → p ≤ Y → p ∣ A+1

theorem first {n : Nat} {S : Nat → Prop} (g : Greedy n S)
    (hn : 1<n) : S 1 := by
  refine (g _).mpr ⟨hn,?_⟩
  intro b hb _
  apply (coprime_iff_no_common_prime (by omega : 0<n-1)).mpr
  intro p hp h1 h0
  have hd := Nat.dvd_sub h0 h1
  rw [show n-b-(n-1)=1 by omega] at hd
  have := hp.1
  have := Nat.le_of_dvd (by decide : 0<1) hd
  omega

theorem center {A Y s d : Nat} {S : Nat → Prop}
    (hw : Wheel A Y) (hA : Y<A) (hy : 3≤Y) (hs : s=1 ∨ s=2)
    (g : Greedy (A+s) S) (hd : d≤Y) (ha : S d) : d≤s := by
  by_cases he : d≤s
  · exact he
  have hc : S (s-1) := by
    rcases hs with rfl | rfl
    · exact greedy_zero g (by omega)
    · exact first g (by omega)
  obtain ⟨p,hp,hpd⟩ := prime_factor (by omega : 1<d-(s-1))
  have := Nat.le_of_dvd (by omega : 0<d-(s-1)) hpd
  have hm := hw p hp (by omega)
  have hx : p ∣ A+s-d := by
    rw [show A+s-d=A+1-(d-(s-1)) by omega]
    exact Nat.dvd_sub hm hpd
  have hz : p ∣ A+s-(s-1) := by rw [show A+s-(s-1)=A+1 by omega]; exact hm
  exact False.elim (Nat.not_coprime_of_dvd_of_dvd hp.1 hx hz
    (greedy_pairwise g ha hc (by omega)))

def Pays (Y s d : Nat) : Prop :=
  2<d+1-s ∧ d+1-s≤Y ∧ Prime (d+1-s)

theorem flank {A Y s d : Nat} {S : Nat → Prop}
    (hw : Wheel A Y) (hA : Y<A) (hy : 3≤Y) (hs : s=0 ∨ s=3)
    (g : Greedy (A+s) S) (hd : d≤Y) (ha : Pays Y s d) : S d := by
  obtain ⟨hp2,hpy,hp⟩ := ha
  refine (g _).mpr ⟨by omega,?_⟩
  intro b hb hsb
  apply (coprime_iff_no_common_prime (by omega : 0<A+s-d)).mpr
  intro q hq hqd hqb
  have hgap := Nat.dvd_sub hqb hqd
  rw [show A+s-b-(A+s-d)=d-b by omega] at hgap
  have hle := Nat.le_of_dvd (by omega : 0<d-b) hgap
  have hm := hw q hq (by omega)
  have hqp := Nat.dvd_sub hm hqd
  rw [show A+1-(A+s-d)=d+1-s by omega] at hqp
  have hq1 := hq.1
  have he := (hp.2 q hqp).resolve_left (by omega)
  have h3 : s=3 := by omega
  have hb2 : b=2 := by
    obtain ⟨k,hk⟩ := hgap
    by_cases h : k≤1
    · have : k=0 ∨ k=1 := by omega
      rcases this with rfl | rfl <;> simp at hk <;> omega
    · have := Nat.mul_le_mul_left q (by omega : 2≤k)
      omega
  have ht : Prime 2 := by
    refine ⟨by decide,?_⟩
    intro a hdv
    have := Nat.le_of_dvd (by decide : 0<2) hdv
    have ha0 : a≠0 := by intro hz; subst a; simp at hdv
    omega
  have htwo := hw 2 ht (by omega)
  have h0 := greedy_zero g (by omega)
  have hdb : 2 ∣ A+s-b := by rw [show A+s-b=A+1 by omega]; exact htwo
  have hd0 : 2 ∣ A+s-0 := by
    rw [show A+s-0=A+1+2 by omega]
    exact Nat.dvd_add htwo (Nat.dvd_refl 2)
  exact Nat.not_coprime_of_dvd_of_dvd ht.1 hdb hd0
    (greedy_pairwise g hsb h0 (by omega))

noncomputable def gain (K Y s : Nat) : Nat :=
  total (List.range' 1 Y) fun d => if Pays Y s d then K/d else 0

theorem total_mono (xs : List Nat) (f g : Nat → Nat)
    (h : ∀ d ∈ xs, f d ≤ g d) : total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons d ds ih =>
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    exact Nat.add_le_add (h d (by simp)) (ih (fun u hu => h u (List.mem_cons_of_mem _ hu)))

theorem center_weight {A Y s : Nat} {S : Nat → Prop}
    (hw : Wheel A Y) (hA : Y<A) (hy : 3≤Y) (hs : s=1 ∨ s=2)
    (g : Greedy (A+s) S) (K : Nat) : weight K Y S ≤ K+K/2 := by
  have he := List.range'_append (s:=1) (step:=1) (m:=2) (n:=Y-2)
  rw [show 2+(Y-2)=Y by omega] at he
  let f := fun d : Nat => if S d then K/d else 0
  have hz : total (List.range' 3 (Y-2)) f ≤ 0 := by
    have hi := total_mono (List.range' 3 (Y-2)) f (fun _ => 0) (by
      intro d hd
      obtain ⟨i,hi,heq⟩ := List.mem_range'.mp hd
      have hn : ¬ S d := fun hd' => by
        have := center hw hA hy hs g (d:=d) (by omega) hd'
        omega
      simp [f,hn])
    have hz : ∀ l : List Nat, total l (fun _ => 0) = 0 := by
      intro l
      induction l with
      | nil => rfl
      | cons d ds ih => simp [total] at ih ⊢; exact ih
    rwa [hz] at hi
  change total _ f ≤ _
  unfold total at hz ⊢
  rw [← he, List.map_append, List.sum_append]
  change f 1 + (f 2 + 0) + ((List.range' 3 (Y-2)).map f).sum ≤ _
  have h1 : f 1 ≤ K := by simp [f]; split <;> omega
  have h2 : f 2 ≤ K/2 := by simp [f]; split <;> omega
  omega

/-- A single budget controls both full-sum jumps. Use (s,r)=(0,1)
for the fall and (s,r)=(3,2) for the rise. -/
theorem valley {A Y G s r : Nat} {S T : Nat → Prop}
    (hw : Wheel A Y) (hA : Y<A) (hy : 3≤Y) (hg : 0<G)
    (hs : s=0 ∨ s=3) (hr : r=1 ∨ r=2)
    (h : Greedy (A+s) S) (g : Greedy (A+r) T) (K : Nat) :
    weight K (A+r-1) T + gain K Y s ≤
      weight K (A+s-1) S + (K+K/2) + budget K A Y G := by
  have hc := center_weight hw hA hy hr g K
  have hf : gain K Y s ≤ weight K Y S := by
    apply total_mono
    intro d hd
    obtain ⟨i,hi,he⟩ := List.mem_range'.mp hd
    by_cases ha : Pays Y s d
    · simp [ha,flank hw hA hy hs h (by omega : d≤Y) ha]
    · simp [ha]
  have hb := common_tail g h (by omega) (by omega) (by omega) hA hg K
  omega

#print axioms first
#print axioms center
#print axioms flank
#print axioms total_mono
#print axioms center_weight
#print axioms valley
end Erdos460.Acquisition.CommonTail
