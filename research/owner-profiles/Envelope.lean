import Profile

namespace Erdos460.Acquisition.Profile
open Classical

def mass (K : Nat) (xs : List Nat) := (xs.map (fun a => K/a)).sum
def products (ps ms : List Nat) := ps.flatMap fun p => ms.map (p * ·)

theorem mass_append (K : Nat) (xs ys : List Nat) :
    mass K (xs++ys) = mass K xs + mass K ys := by
  simp [mass]

/-- Right-hand representations may overlap. Each left-hand value only
needs one representation because the left list has no duplicates. -/
theorem mass_le (K : Nat) {xs ys : List Nat} (hn : xs.Nodup)
    (h : ∀ x ∈ xs, x ∈ ys) : mass K xs ≤ mass K ys := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := List.nodup_cons.mp hn
    have hm := h x (by simp)
    have hi := ih (ys:=ys.erase x) hxs (by
      intro y hy
      have hne : y≠x := by intro e; subst y; exact hx hy
      exact (List.mem_erase_of_ne hne).mpr (h y (List.mem_cons_of_mem _ hy)))
    have he : mass K ys = K/x + mass K (ys.erase x) :=
      ((List.perm_cons_erase hm).map (fun a => K/a)).sum_nat
    rw [he]
    exact Nat.add_le_add_left hi _

theorem scale_div {K p : Nat} (hp : p ∣ K) (m : Nat) :
    K*(K/(p*m)) ≤ (K/p)*(K/m) := by
  rw [Nat.mul_comm p m, ← Nat.div_div_eq_div_mul]
  calc
    _ = (K/p)*(p*(K/m/p)) := by rw [← Nat.mul_assoc, Nat.div_mul_cancel hp]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)

theorem scale_row {K p : Nat} (hp : p ∣ K) (ms : List Nat) :
    K * mass K (ms.map (p * ·)) ≤ K/p * mass K ms := by
  induction ms with
  | nil => simp [mass]
  | cons m ms ih =>
    simp only [mass,List.map_cons,List.sum_cons,Nat.mul_add] at ih ⊢
    exact Nat.add_le_add (scale_div hp m) ih

theorem product_budget {K : Nat} (ps ms : List Nat) (h : ∀ p ∈ ps, p ∣ K) :
    K * mass K (products ps ms) ≤ mass K ps * mass K ms := by
  induction ps with
  | nil => simp [mass,products]
  | cons p ps ih =>
    change K * mass K (ms.map (p * ·) ++ products ps ms) ≤
      (K/p + mass K ps) * mass K ms
    rw [mass_append,Nat.mul_add,Nat.add_mul]
    exact Nat.add_le_add (scale_row (h p (by simp)) ms)
      (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)))

def Smooth (E : Nat → Prop) (a : Nat) := ∀ p, Prime p → p ∣ a → E p

noncomputable def rows (D : Nat) (P : Nat → Prop) :=
  (List.range' 1 D).filter fun a => decide (P a)

theorem mem_rows {a D : Nat} {P : Nat → Prop} :
    a ∈ rows D P ↔ 0<a ∧ a≤D ∧ P a := by
  simp only [rows,List.mem_filter,List.mem_range',decide_eq_true_eq]
  constructor
  · rintro ⟨⟨i,hi,he⟩,h⟩
    exact ⟨by omega,by omega,h⟩
  · rintro ⟨ha,hd,h⟩
    exact ⟨⟨a-1,by omega,by omega⟩,h⟩

theorem rows_nodup (D : Nat) (P : Nat → Prop) : (rows D P).Nodup :=
  List.filter_sublist.nodup (List.nodup_range' 1)

/-- The sets can be arbitrary. No primality, disjointness or
independence is assumed of the two lists of factors. -/
structure Batch where
  P : List Nat
  Q : List Nat
  M : Nat

def Extend (E : Nat → Prop) (B : Batch) (p : Nat) :=
  E p ∨ p ∈ B.Q ∨ p ∈ B.P

/-- A selected owner below the product is a certificate against that
product. Different products can use different owners and labels. -/
def Shield (n D : Nat) (S : Nat → Prop) (B : Batch) : Prop :=
  ∀ p ∈ B.P, ∀ m, 0<m → m≤B.M → p*m≤D →
    ∃ b q, S b ∧ b<p*m ∧ Prime q ∧ q ∣ n-b ∧ q ∣ p*m-b

theorem blocked {n D : Nat} {S B} (g : Greedy n S) (sh : Shield n D S B)
    {p m : Nat} (hp : p ∈ B.P) (hm : 0<m) (hM : m≤B.M) (hd : p*m≤D) :
    ¬ S (p*m) := by
  intro ha
  obtain ⟨b,q,hb,hlt,hq,hqn,hgap⟩ := sh p hp m hm hM hd
  have han := ((g _).mp ha).1
  have hqa := Nat.dvd_sub hqn hgap
  rw [show n-b-(p*m-b)=n-p*m by omega] at hqa
  exact Nat.not_coprime_of_dvd_of_dvd hq.1 hqn hqa (greedy_pairwise g hb ha (by omega))

noncomputable def kept (D : Nat) (S E : Nat → Prop) :=
  rows D (fun a => S a ∧ Smooth E a)

noncomputable def tail (D M : Nat) (E : Nat → Prop) :=
  rows D (fun a => M<a ∧ Smooth E a)

theorem cover {n D : Nat} {S B} (g : Greedy n S) (sh : Shield n D S B)
    (E : Nat → Prop) {a : Nat} (ha : a ∈ kept D S (Extend E B)) :
    a ∈ kept D S E ++ products B.Q (tail D 0 (Extend E B)) ++
      products B.P (tail D B.M (Extend E B)) := by
  obtain ⟨ha0,haD,hsa,hsm⟩ := mem_rows.mp ha
  by_cases hold : Smooth E a
  · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
      (mem_rows.mpr ⟨ha0,haD,hsa,hold⟩))))
  have hex : ∃ p, Prime p ∧ p ∣ a ∧ ¬ E p := by
    by_cases hx : ∃ p, Prime p ∧ p ∣ a ∧ ¬ E p
    · exact hx
    · exact False.elim (hold fun p hp hd => by
        by_cases he : E p
        · exact he
        · exact False.elim (hx ⟨p,hp,hd,he⟩))
  obtain ⟨p,hp,hpa,hne⟩ := hex
  have hnew := (hsm p hp hpa).resolve_left hne
  obtain ⟨m,rfl⟩ := hpa
  have hmp := Nat.dvd_mul_left m p
  have hmD := Nat.le_of_dvd ha0 hmp
  have hm : 0<m := Nat.pos_of_ne_zero (by intro he; simp [he] at ha0)
  have hms : Smooth (Extend E B) m := fun q hq hd => hsm q hq (Nat.dvd_trans hd hmp)
  rcases hnew with hq|hp'
  · apply List.mem_append.mpr
    apply Or.inl
    apply List.mem_append.mpr
    apply Or.inr
    exact List.mem_flatMap.mpr ⟨p,hq,List.mem_map.mpr ⟨m,
      mem_rows.mpr ⟨hm,by omega,hm,hms⟩,rfl⟩⟩
  · have hbig : B.M < m := Nat.lt_of_not_ge (fun hle => blocked g sh hp' hm hle haD hsa)
    apply List.mem_append.mpr
    apply Or.inr
    exact List.mem_flatMap.mpr ⟨p,hp',List.mem_map.mpr ⟨m,
      mem_rows.mpr ⟨hm,by omega,hbig,hms⟩,rfl⟩⟩

noncomputable def fee (K D : Nat) (E : Nat → Prop) (B : Batch) :=
  mass K B.Q * mass K (tail D 0 (Extend E B)) +
  mass K B.P * mass K (tail D B.M (Extend E B))

theorem step {n D K : Nat} {S B} (g : Greedy n S) (sh : Shield n D S B)
    (scale : ∀ p ∈ B.P++B.Q, p ∣ K) (E : Nat → Prop) :
    K*mass K (kept D S (Extend E B)) ≤ K*mass K (kept D S E) + fee K D E B := by
  have h := Nat.mul_le_mul_left K
    (mass_le K (rows_nodup _ _) (fun _ ha => cover g sh E ha))
  rw [mass_append,mass_append,Nat.mul_add,Nat.mul_add] at h
  have hq := product_budget (K:=K) B.Q (tail D 0 (Extend E B))
    (fun p hp => scale p (List.mem_append.mpr (.inr hp)))
  have hp := product_budget (K:=K) B.P (tail D B.M (Extend E B))
    (fun p hp => scale p (List.mem_append.mpr (.inl hp)))
  unfold kept at h ⊢
  unfold fee
  omega

#print axioms mass_append
#print axioms mass_le
#print axioms scale_div
#print axioms scale_row
#print axioms product_budget
#print axioms mem_rows
#print axioms rows_nodup
#print axioms blocked
#print axioms cover
#print axioms step
end Erdos460.Acquisition.Profile
