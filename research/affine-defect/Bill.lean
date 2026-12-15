import Affine

namespace Erdos460.Acquisition.Affine
open Classical

def total (xs : List Nat) (w : Nat → Nat) := (xs.map w).sum
def price (K p : Nat) := K/(3*p)
noncomputable def credit (K : Nat) (S : Nat → Prop) (e : Nat) :=
  if S e then K/e else 0
noncomputable def charge (K : Nat) (L : Line) (n : Nat) (d : Nat → Nat) (q p : Nat) :=
  if Hit L n (d p) q then price K p else 0
noncomputable def prefixCost (K D : Nat) (S : Nat → Prop) :=
  total (List.range' 1 D) (credit K S)
noncomputable def losses (K : Nat) (L : Line) (n : Nat) (d : Nat → Nat)
    (ps qs : List Nat) :=
  total qs fun q => total ps (charge K L n d q)

theorem sum_mono (xs : List Nat) (f g : Nat → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    exact Nat.add_le_add (h x (by simp)) (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)))

theorem sum_add (xs : List Nat) (f g : Nat → Nat) :
    total xs (fun q => f q + g q) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    omega

theorem price_le {L : Line} {n D p d : Nat} (hr : Row L n D p d) :
    d≤3*p := by
  obtain ⟨_,_,_,hv,_,he⟩ := hr
  have := Nat.le_mul_of_pos_left d L.pos
  unfold val at he
  rcases he with he|⟨_,he⟩ <;> omega

theorem sum_member {q : Nat} {qs : List Nat} (hm : q ∈ qs) (w : Nat → Nat) :
    w q ≤ total qs w := by
  have h := ((List.perm_cons_erase hm).map w).sum_nat
  simp only [List.map_cons,List.sum_cons] at h
  unfold total
  omega

theorem bill_aux {L : Line} {n D : Nat} {S : Nat → Prop}
    (g : Greedy n S) (hf : RootFree L S) (hD : D<n) (K : Nat)
    (d : Nat → Nat) (ps qs es : List Nat) (hn : ps.Nodup)
    (hr : ∀ p ∈ ps, Row L n D p (d p))
    (hq : ∀ p ∈ ps, ∀ q, Hit L n (d p) q → q ∈ qs)
    (he : ∀ p ∈ ps, ∀ e, e≤d p → Paid L S p e → e ∈ es) :
    total ps (price K) ≤ total es (credit K S) + losses K L n d ps qs := by
  induction ps generalizing es with
  | nil => simp [total]
  | cons p ps ih =>
    obtain ⟨hnp,hnd⟩ := List.nodup_cons.mp hn
    have hrow := hr p (by simp)
    have hr' := fun a (ha : a ∈ ps) => hr a (List.mem_cons_of_mem _ ha)
    have hq' := fun a (ha : a ∈ ps) => hq a (List.mem_cons_of_mem _ ha)
    have hl : losses K L n d (p::ps) qs =
        total qs (fun q => charge K L n d q p) + losses K L n d ps qs :=
      sum_add qs (fun q => charge K L n d q p) (fun q => total ps (charge K L n d q))
    rw [hl,show total (p::ps) (price K) = price K p + total ps (price K) by rfl]
    rcases owner_or_hit g hf hD hrow with ⟨e,hed,hpaid⟩ | ⟨q,hh⟩
    · have hem := he p (by simp) e hed hpaid
      have hrest : ∀ a ∈ ps, ∀ z, z≤d a → Paid L S a z → z ∈ es.erase e := by
        intro a ha z hz hpz
        have hne : z≠e := by
          intro hze
          subst z
          have har := hr' a ha
          have heq := source_unique hrow.1 hrow.2.1 har.1 har.2.1 hpaid hpz
          exact hnp (heq.symm ▸ ha)
        exact (List.mem_erase_of_ne hne).mpr (he a (List.mem_cons_of_mem _ ha) z hz hpz)
      have hi := ih (es.erase e) hnd hr' hq' hrest
      have hsum : total es (credit K S) =
          credit K S e + total (es.erase e) (credit K S) :=
        ((List.perm_cons_erase hem).map (credit K S)).sum_nat
      have hp : price K p ≤ credit K S e := by
        rw [credit,ite_eq_left hpaid.1]
        exact Nat.div_le_div_left (Nat.le_trans hed (price_le hrow)) hpaid.2.1
      omega
    · have hi := ih es hnd hr' hq' (fun a ha => he a (List.mem_cons_of_mem _ ha))
      have hm := sum_member (hq p (by simp) q hh) (fun x => charge K L n d x p)
      have hp : charge K L n d q p = price K p := ite_eq_left hh
      omega

/-- Choose any independent source primes and any covering inventory of
defects. Each exception pays its own hits, with no disjointness premise. -/
theorem affine_bill {L : Line} {n D : Nat} {S : Nat → Prop}
    (g : Greedy n S) (hf : RootFree L S) (hD : D<n) (K : Nat)
    (d : Nat → Nat) (ps qs : List Nat) (hn : ps.Nodup)
    (hr : ∀ p ∈ ps, Row L n D p (d p))
    (hq : ∀ p ∈ ps, ∀ q, Hit L n (d p) q → q ∈ qs) :
    total ps (price K) ≤ prefixCost K D S + losses K L n d ps qs := by
  apply bill_aux g hf hD K d ps qs _ hn hr hq
  intro p hp e he ha
  have := (hr p hp).2.2.2.2.1
  have := ha.2.1
  exact List.mem_range'.mpr ⟨e-1,by omega,by omega⟩

/-- A large clean-source inventory forces weight even without an
estimate on the aggregate fee of each exceptional residue. -/
theorem clean_bill {L : Line} {n D : Nat} {S : Nat → Prop}
    (g : Greedy n S) (hf : RootFree L S) (hD : D<n) (K : Nat)
    (d : Nat → Nat) (ps : List Nat) (hn : ps.Nodup)
    (hr : ∀ p ∈ ps, Row L n D p (d p))
    (hc : ∀ p ∈ ps, ∀ q, ¬ Hit L n (d p) q) :
    total ps (price K) ≤ prefixCost K D S := by
  have h := affine_bill g hf hD K d ps [] hn hr
    (fun p hp q hq => False.elim (hc p hp q hq))
  simpa [losses,total] using h

#print axioms sum_mono
#print axioms sum_add
#print axioms price_le
#print axioms sum_member
#print axioms bill_aux
#print axioms affine_bill
#print axioms clean_bill
end Erdos460.Acquisition.Affine
