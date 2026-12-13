import AcquisitionFixedPoint

/-! Fixed-cutoff comparison of full anchored greedy sums.
All weights are floor(K/d). Taking K divisible by all denominators
recovers exact reciprocal inequalities after division by K. -/
namespace Erdos460.Acquisition.CommonTail
open Classical

def Clear (m z : Nat) : Prop := ∀ p, Prime p → p ∣ m → z < p

def Band (A Y G t : Nat) : Prop :=
  Clear (A-t) Y ∧ (∀ p, Prime p → p ∣ A-t → t < G*p) ∧
    ¬ Clear (A-t) (t+Y)

noncomputable def entry (K Y s : Nat) (S : Nat → Prop) (t : Nat) : Nat :=
  if Y < s+t ∧ S (s+t) then K/(s+t) else 0

/-- One arithmetic error for every shift. The first branch includes
marks crossing the fixed prefix boundary. -/
noncomputable def errorRow (K A Y G t : Nat) : Nat :=
  if t ≤ Y then (if Clear (A-t) Y then K/Y else 0)
  else if Clear (A-t) (t+Y) then K/t - K/(t+Y)
  else if Band A Y G t then K/t else 0

def fee (K Y G p : Nat) : Nat := if p ≤ Y then K/Y else K/(G*p)

noncomputable def primes (A : Nat) : List Nat :=
  (List.range A).filter fun p => decide (Prime p)

def total (xs : List Nat) (f : Nat → Nat) : Nat := (xs.map f).sum

noncomputable def budget (K A Y G : Nat) : Nat :=
  total (List.range' 1 (A-1)) (errorRow K A Y G) +
  total (primes A) (fee K Y G)

noncomputable def weight (K D : Nat) (S : Nat → Prop) : Nat :=
  total (List.range' 1 D) fun d => if S d then K/d else 0

theorem forced {A Y t s : Nat} {S : Nat → Prop}
    (h : Greedy (A+s) S) (ht : t<A) (hs : s≤Y)
    (hc : Clear (A-t) (t+Y)) : S (s+t) := by
  refine (h _).mpr ⟨by omega, ?_⟩
  intro b hb _
  apply (coprime_iff_no_common_prime (by omega : 0<A+s-(s+t))).mpr
  intro p hp hd hb'
  have hgap := Nat.dvd_sub hb' hd
  rw [show A+s-b-(A+s-(s+t))=s+t-b by omega] at hgap
  rw [show A+s-(s+t)=A-t by omega] at hd
  have := hc p hp hd
  have := Nat.le_of_dvd (by omega : 0<s+t-b) hgap
  omega

/-- Either the common error pays the difference or a selected mark
provides a specific prime which can pay only once in this scan. -/
theorem row {A Y G t s r : Nat} {S T : Nat → Prop}
    (g : Greedy (A+r) T) (ht : t<A) (hs : s≤Y) (hr : r≤Y)
    (hy : 0<Y) (hg : 0<G) (K : Nat) :
    entry K Y s S t ≤ entry K Y r T t + errorRow K A Y G t ∨
    ∃ p, Prime p ∧ p ∣ A-t ∧ S (s+t) ∧ entry K Y s S t ≤ fee K Y G p := by
  by_cases ha : Y < s+t ∧ S (s+t)
  · have he : entry K Y s S t = K/(s+t) := ite_eq_left ha
    rw [he]
    by_cases hc : Clear (A-t) Y
    · by_cases hty : t≤Y
      · left
        rw [errorRow, ite_eq_left hty, ite_eq_left hc]
        have := Nat.div_le_div_left (a:=K) (Nat.le_of_lt ha.1) hy
        omega
      have hu := Nat.div_le_div_left (a:=K) (by omega : t≤s+t) (by omega)
      by_cases hd : Clear (A-t) (t+Y)
      · left
        have htr : Y<r+t ∧ T (r+t) := ⟨by omega, forced g ht hr hd⟩
        rw [errorRow, ite_eq_right hty, ite_eq_left hd, entry, ite_eq_left htr]
        have := Nat.div_le_div_left (a:=K) (by omega : r+t≤t+Y) (by omega)
        omega
      by_cases hf : ∃ p, Prime p ∧ p ∣ A-t ∧ G*p≤t
      · obtain ⟨p,hp,hpt,hf⟩ := hf
        have hpy := hc p hp hpt
        right
        refine ⟨p,hp,hpt,ha.2,?_⟩
        rw [fee, ite_eq_right (by omega : ¬p≤Y)]
        exact Nat.div_le_div_left (by omega) (Nat.mul_pos hg (by omega))
      · left
        have hb : Band A Y G t :=
          ⟨hc,fun p hp hpt => Nat.lt_of_not_ge fun hle => hf ⟨p,hp,hpt,hle⟩,hd⟩
        rw [errorRow, ite_eq_right hty, ite_eq_right hd, ite_eq_left hb]
        omega
    · right
      have hex : ∃ p, Prime p ∧ p ∣ A-t ∧ p≤Y := by
        by_cases h : ∃ p, Prime p ∧ p ∣ A-t ∧ p≤Y
        · exact h
        · exact False.elim (hc fun p hp hpt => Nat.lt_of_not_ge fun hle => h ⟨p,hp,hpt,hle⟩)
      obtain ⟨p,hp,hpt,hpy⟩ := hex
      refine ⟨p,hp,hpt,ha.2,?_⟩
      rw [fee, ite_eq_left hpy]
      exact Nat.div_le_div_left (Nat.le_of_lt ha.1) hy
  · left
    rw [entry, ite_eq_right ha]
    exact Nat.zero_le _

theorem compare_rows {A Y G s r : Nat} {S T : Nat → Prop}
    (h : Greedy (A+s) S) (g : Greedy (A+r) T)
    (hs : s≤Y) (hr : r≤Y) (hy : 0<Y) (hg : 0<G)
    (K : Nat) (xs ps : List Nat) (hn : xs.Nodup) (hx : ∀ t ∈ xs, t<A)
    (hc : ∀ t ∈ xs, S (s+t) → ∀ p, Prime p → p ∣ A-t → p ∈ ps) :
    total xs (entry K Y s S) ≤ total xs (entry K Y r T) +
      total xs (errorRow K A Y G) + total ps (fee K Y G) := by
  induction xs generalizing ps with
  | nil => simp [total]
  | cons t ts ih =>
    obtain ⟨hnt,hnd⟩ := List.nodup_cons.mp hn
    have hts : ∀ u ∈ ts, u<A := fun u hu => hx u (List.mem_cons_of_mem _ hu)
    have hd := row (S:=S) g (hx t (by simp)) hs hr hy hg K
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    rcases hd with hb | ⟨p,hp,hpt,hst,hbill⟩
    · have := ih ps hnd hts (fun u hu => hc u (List.mem_cons_of_mem _ hu))
      omega
    · have hm := hc t (by simp) hst p hp hpt
      have hrest : ∀ u ∈ ts, S (s+u) → ∀ q, Prime q → q ∣ A-u → q ∈ ps.erase p := by
        intro u hu hsu q hq hqu
        have hne : q ≠ p := by
          intro he
          subst q
          have heq := unique_owner h hp hst hsu
            (by rw [show A+s-(s+t)=A-t by omega]; exact hpt)
            (by rw [show A+s-(s+u)=A-u by omega]; exact hqu)
          exact hnt (by rw [show t=u by omega]; exact hu)
        exact (List.mem_erase_of_ne hne).mpr (hc u (List.mem_cons_of_mem _ hu) hsu q hq hqu)
      have hi := ih (ps.erase p) hnd hts hrest
      have hsum := ((List.perm_cons_erase hm).map (fee K Y G)).sum_nat
      simp only [List.map_cons, List.sum_cons] at hsum
      omega

theorem tail_split {A Y s : Nat} (hA : Y<A) (hs : s≤Y)
    (K : Nat) (S : Nat → Prop) :
    weight K (A+s-1) S = weight K Y S +
      total (List.range' 1 (A-1)) (entry K Y s S) := by
  let f := fun d : Nat => if S d then K/d else 0
  let w := fun d : Nat => if Y < d ∧ S d then K/d else 0
  have splitAt (b c : Nat) (hbc : b≤c) (v : Nat → Nat) :
      total (List.range' 1 c) v =
      total (List.range' 1 b) v + total (List.range' (1+b) (c-b)) v := by
    have he := List.range'_append (s:=1) (step:=1) (m:=b) (n:=c-b)
    rw [Nat.one_mul, Nat.add_sub_of_le hbc] at he
    unfold total
    rw [← he, List.map_append, List.sum_append]
  have hz (b : Nat) (hb : b≤Y) : total (List.range' 1 b) w = 0 := by
    have he : (List.range' 1 b).map w = (List.range' 1 b).map (fun _ => (0:Nat)) := by
      apply List.map_congr_left
      intro d hd
      obtain ⟨i,hi,he⟩ := List.mem_range'.mp hd
      simp [w, show ¬Y<d by omega]
    unfold total
    rw [he]
    generalize List.range' 1 b = l
    clear he
    induction l with
    | nil => rfl
    | cons a l ih => simp [ih]
  have eq : total (List.range' (1+Y) (A+s-1-Y)) f =
      total (List.range' (1+Y) (A+s-1-Y)) w := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro d hd
    obtain ⟨i,hi,he⟩ := List.mem_range'.mp hd
    simp [w,f,show Y<d by omega]
  have et : total (List.range' 1 (A+s-1)) w =
      total (List.range' 1 (A-1)) (entry K Y s S) := by
    rw [splitAt s _ (by omega), hz s hs, Nat.zero_add,
        show A+s-1-s=A-1 by omega, Nat.add_comm 1 s]
    unfold total
    rw [← List.map_add_range' (a:=s), List.map_map]
    rfl
  change total _ f = total _ f + _
  rw [splitAt Y (A+s-1) (by omega) f, eq, ← et,
      splitAt Y (A+s-1) (by omega) w, hz Y (Nat.le_refl _), Nat.zero_add]

/-- Full anchored sums minus their fixed Y-prefixes differ by at most
one common budget for the entire window, by swapping (s,S) and (r,T). -/
theorem common_tail {A Y G s r : Nat} {S T : Nat → Prop}
    (h : Greedy (A+s) S) (g : Greedy (A+r) T)
    (hs : s≤Y) (hr : r≤Y) (hy : 0<Y) (hA : Y<A) (hg : 0<G) (K : Nat) :
    weight K (A+s-1) S + weight K Y T ≤
      weight K (A+r-1) T + weight K Y S + budget K A Y G := by
  have hx : ∀ t ∈ List.range' 1 (A-1), 0<t ∧ t<A := by
    intro t ht
    obtain ⟨i,hi,he⟩ := List.mem_range'.mp ht
    omega
  have hb := compare_rows h g hs hr hy hg K (List.range' 1 (A-1)) (primes A)
    (List.nodup_range' 1) (fun t ht => (hx t ht).2) (by
      intro t ht _ p hp hd
      obtain ⟨ht0,htA⟩ := hx t ht
      have := Nat.le_of_dvd (by omega : 0<A-t) hd
      simp [primes,hp,show p<A by omega])
  rw [tail_split hA hs, tail_split hA hr]
  unfold budget
  omega

#print axioms forced
#print axioms row
#print axioms compare_rows
#print axioms tail_split
#print axioms common_tail
end Erdos460.Acquisition.CommonTail
