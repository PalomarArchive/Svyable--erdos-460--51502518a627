import ReuseCapacity

set_option autoImplicit false
set_option warningAsError true

namespace Erdos460.ReuseCapacity

/-- Repeated gcd removal, not just one copy of each reserved factor. -/
def stripFuel (m : Nat) : Nat → Nat → Nat
  | 0, x => x
  | f+1, x =>
    if Nat.gcd x m = 1 then x
    else stripFuel m f (x / Nat.gcd x m)

def strip (m x : Nat) : Nat := stripFuel m x x

/-- Removal preserves every factor coprime to the reserve, and sufficient
fuel leaves no common factor with it. -/
theorem stripFuel_spec (m f x : Nat) (hx : 0 < x) :
    0 < stripFuel m f x ∧ stripFuel m f x ∣ x ∧
    (x ≤ f → Nat.Coprime (stripFuel m f x) m) ∧
    (∀ p : Nat, Nat.Coprime p m → p ∣ x → p ∣ stripFuel m f x) := by
  induction f generalizing x with
  | zero =>
    simp only [stripFuel]
    exact ⟨hx, Nat.dvd_refl _, fun h => False.elim (by omega), fun _ _ h => h⟩
  | succ f ih =>
    unfold stripFuel
    split
    · rename_i h
      exact ⟨hx, Nat.dvd_refl _, fun _ => h, fun _ _ hp => hp⟩
    · rename_i h
      let g := Nat.gcd x m
      have hgpos : 0 < g := Nat.gcd_pos_of_pos_left m hx
      have hg2 : 1 < g := by change g ≠ 1 at h; omega
      have hgd : g ∣ x := Nat.gcd_dvd_left _ _
      have hle := Nat.le_of_dvd hx hgd
      have hy : 0 < x/g := Nat.div_pos hle hgpos
      have hylt : x/g < x := Nat.div_lt_self hx hg2
      have hs := ih (x/g) hy
      refine ⟨hs.1, Nat.dvd_trans hs.2.1 (Nat.div_dvd_of_dvd hgd),
        fun hf => hs.2.2.1 (by omega), ?_⟩
      intro p hp hpx
      have hpg : Nat.Coprime p g :=
        Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_right x m) hp
      have hd : p ∣ x/g := (Nat.dvd_div_iff_mul_dvd hgd).mpr
        (hpg.symm.mul_dvd_of_dvd_of_dvd hgd hpx)
      exact hs.2.2.2 p hp hd

theorem strip_spec (m x : Nat) (hx : 0 < x) :
    0 < strip m x ∧ strip m x ∣ x ∧ Nat.Coprime (strip m x) m ∧
    (∀ p : Nat, Nat.Coprime p m → p ∣ x → p ∣ strip m x) := by
  have hs := stripFuel_spec m x x hx
  exact ⟨hs.1,hs.2.1,hs.2.2.1 (Nat.le_refl _),hs.2.2.2⟩

/-- All genuinely earlier owners are reserved, not merely q or the anchor. -/
def reserve (n : Nat) (sel : Nat → Bool) (d : Nat) : Nat :=
  n * (((List.range d).filter sel).map fun b => n-b).prod

theorem future_coprime_reserve {n d t p : Nat} {sel : Nat → Bool}
    (h : Greedy n sel) (ht : sel t = true) (hdt : d < t) (hp : p ∣ n-t) :
    Nat.Coprime p (reserve n sel d) := by
  have hpa : Nat.Coprime p n :=
    Nat.Coprime.coprime_dvd_left hp ((h t).mp ht).2.2.1
  unfold reserve
  apply hpa.mul_right
  apply coprime_prod
  intro m hm
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
  obtain ⟨hbd,hbs⟩ := List.mem_filter.mp hb
  have hb' := List.mem_range.mp hbd
  exact Nat.Coprime.coprime_dvd_left hp
    (((h t).mp ht).2.2.2 b (by omega) hbs)

/-- Exact quotient progression: (n-a-2qj)/q = (n-a)/q-2j. -/
theorem cofactor_formula {n a q j : Nat} (hq : 0 < q)
    (hqa : q ∣ n-a) :
    (n-(a+2*q*j))/q = (n-a)/q - 2*j := by
  have hm : q*((n-a)/q) = n-a := by
    rw [Nat.mul_comm, Nat.div_mul_cancel hqa]
  have hs : q*(2*j) = 2*q*j := by
    rw [← Nat.mul_assoc, Nat.mul_comm q 2]
  apply Nat.div_eq_of_eq_mul_right hq
  rw [Nat.mul_sub_left_distrib, hm, hs]
  omega

/-- Exact available cofactor at a hit after removing all prime powers
shared with earlier marks. The delayed prime must survive this operation. -/
def liveCofactor (n : Nat) (sel : Nat → Bool) (q d : Nat) : Nat :=
  strip (reserve n sel d) ((n-d)/q)

theorem delayed_survives {n d t p q : Nat} {sel : Nat → Bool}
    (h : Greedy n sel) (ht : sel t = true) (hdt : d < t)
    (hq : 0 < q) (hpd : p ∣ n-d) (hqd : q ∣ n-d) (hpt : p ∣ n-t)
    (hpq : Nat.Coprime p q) : p ∣ liveCofactor n sel q d := by
  have htn := ((h t).mp ht).2.1
  have hx : 0 < (n-d)/q := Nat.div_pos
    (Nat.le_of_dvd (by omega : 0 < n-d) hqd) hq
  have hpco : p ∣ (n-d)/q := (Nat.dvd_div_iff_mul_dvd hqd).mpr
    (hpq.symm.mul_dvd_of_dvd_of_dvd hqd hpd)
  exact (strip_spec _ _ hx).2.2.2 p (future_coprime_reserve h ht hdt hpt) hpco

def liveCofactors (n : Nat) (sel : Nat → Bool) (a q D : Nat) : List Nat :=
  (List.range ((D-a)/(2*q))).map fun i => liveCofactor n sel q (a+2*q*(i+1))

theorem live_mem {n a q D d : Nat} {sel : Nat → Bool}
    (ha : a < d) (hd : d ≤ D) (hDn : D < n)
    (hq : 0 < q) (h2q : Nat.Coprime 2 q)
    (haodd : a % 2 = 1) (hdodd : d % 2 = 1)
    (hqa : q ∣ n-a) (hqd : q ∣ n-d) :
    liveCofactor n sel q d ∈ liveCofactors n sel a q D := by
  obtain ⟨j,hj,he⟩ := blocker_progression ha (by omega) hq h2q haodd hdodd hqa hqd
  have hjle : j ≤ (D-a)/(2*q) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 2*q)).mpr
    rw [Nat.mul_comm]
    omega
  unfold liveCofactors
  apply List.mem_map.mpr
  refine ⟨j-1,List.mem_range.mpr (by omega),?_⟩
  rw [show j-1+1=j by omega,← he]

theorem map_prod_dvd {xs : List Nat} {f g : Nat → Nat}
    (h : ∀ i ∈ xs, f i ∣ g i) : (xs.map f).prod ∣ (xs.map g).prod := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    simp only [List.map_cons,List.prod_cons]
    exact Nat.dvd_trans (Nat.mul_dvd_mul_right (h i (by simp)) _)
      (Nat.mul_dvd_mul_left _ (ih (fun j hj => h j (by simp [hj]))))

theorem cofactor_pos {n a q D i : Nat}
    (hDn : D < n) (hq : 0 < q) (hqa : q ∣ n-a)
    (hi : i < (D-a)/(2*q)) : 0 < (n-(a+2*q*(i+1)))/q := by
  have hmul := (Nat.le_div_iff_mul_le (by omega : 0 < 2*q)).mp
    (show i+1 ≤ (D-a)/(2*q) by omega)
  rw [Nat.mul_comm] at hmul
  have had : a ≤ D := by
    by_cases hh : a ≤ D
    · exact hh
    · have hz : D-a = 0 := by omega
      rw [hz, Nat.zero_div] at hi
      omega
  have hmark : 0 < n-(a+2*q*(i+1)) := by omega
  have hqd : q ∣ n-(a+2*q*(i+1)) := by
    have hstride : q ∣ 2*q*(i+1) := Nat.dvd_trans
      (Nat.dvd_mul_left q 2) (Nat.dvd_mul_right (2*q) (i+1))
    have hsub := Nat.dvd_sub hqa hstride
    rwa [show (n-a)-2*q*(i+1) = n-(a+2*q*(i+1)) by omega] at hsub
  exact Nat.div_pos (Nat.le_of_dvd hmark hqd) hq

theorem live_product_dvd_raw {n a q D : Nat} {sel : Nat → Bool}
    (hDn : D < n) (hq : 0 < q) (hqa : q ∣ n-a) :
    (liveCofactors n sel a q D).prod ∣ (cofactors n a q D).prod := by
  unfold liveCofactors cofactors liveCofactor
  apply map_prod_dvd
  intro i hi
  exact (strip_spec _ _ (cofactor_pos hDn hq hqa (List.mem_range.mp hi))).2.1

theorem live_product_pos {n a q D : Nat} {sel : Nat → Bool}
    (hDn : D < n) (hq : 0 < q) (hqa : q ∣ n-a) :
    0 < (liveCofactors n sel a q D).prod := by
  apply prod_pos_of_all
  intro x hx
  unfold liveCofactors at hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  exact (strip_spec _ _ (cofactor_pos hDn hq hqa (List.mem_range.mp hi))).1

/-- The old product budget survives *complete causal depletion*:
every earlier acquired prime power can be removed at each hit,
even when distinct delayed primes reuse the same blocker or hit. -/
theorem greedy_depleted_capacity {n a q D P : Nat} {ps : List Nat}
    {sel : Nat → Bool} (h : Greedy n sel) (heven : 2 ∣ n)
    (hDn : D < n) (hq : 2 ≤ q) (ha : sel a = true) (hqa : q ∣ n-a)
    (hc : ps.Pairwise Nat.Coprime) (hP : ∀ p ∈ ps, P ≤ p)
    (hhit : ∀ p ∈ ps, ∃ d t, a < d ∧ d ≤ D ∧ d < t ∧
      sel t = true ∧ Nat.Coprime (n-d) n ∧
      p ∣ n-d ∧ q ∣ n-d ∧ p ∣ n-t) :
    ps.prod ∣ (liveCofactors n sel a q D).prod ∧
    P^ps.length ≤ (liveCofactors n sel a q D).prod ∧
    (liveCofactors n sel a q D).prod ∣ (cofactors n a q D).prod := by
  have hca := ((h a).mp ha).2.2.1
  have han := ((h a).mp ha).2.1
  have h2q : Nat.Coprime 2 q :=
    (Nat.Coprime.coprime_dvd_right heven
      (Nat.Coprime.coprime_dvd_left hqa hca)).symm
  have hdvd : ps.prod ∣ (liveCofactors n sel a q D).prod := by
    apply pairwise_prod_dvd hc
    intro p hp
    obtain ⟨d,t,had,hdD,hdt,ht,hcd,hpd,hqd,hpt⟩ := hhit p hp
    have hpq := delayed_factor_coprime h ha ht (by omega : a<t) hpt hqa
    have hmem := live_mem (sel := sel) had hdD hDn (by omega : 0<q) h2q
      (eligible_odd heven han hca) (eligible_odd heven (by omega) hcd) hqa hqd
    exact dvd_prod_of_mem hmem
      (delayed_survives h ht hdt (by omega) hpd hqd hpt hpq)
  exact ⟨hdvd,Nat.le_trans (pow_length_le_prod hP)
    (Nat.le_of_dvd (live_product_pos hDn (by omega) hqa) hdvd),
    live_product_dvd_raw hDn (by omega) hqa⟩

/-- Maximality, not just survival: among divisors of x, precisely the
ones coprime to the reserve divide the depleted cofactor. -/
theorem strip_dvd_iff (m x p : Nat) (hx : 0 < x) :
    p ∣ strip m x ↔ p ∣ x ∧ Nat.Coprime p m := by
  have hs := strip_spec m x hx
  constructor
  · intro hd
    exact ⟨Nat.dvd_trans hd hs.2.1,
      Nat.Coprime.coprime_dvd_left hd hs.2.2.1⟩
  · intro hd
    exact hs.2.2.2 p hd.2 hd.1

/-- Any reserved divisor can be removed from the upper bound in one
exact divisibility step, even when it is a large prime power. -/
theorem reserve_divisor_budget {m x r : Nat}
    (hx : 0 < x) (hr : r ∣ x) (hrm : r ∣ m) :
    r * strip m x ∣ x := by
  have hs := strip_spec m x hx
  have hc := Nat.Coprime.coprime_dvd_right hrm hs.2.2.1
  exact hc.symm.mul_dvd_of_dvd_of_dvd hr hs.2.1

theorem strip_strict_of_reserved {m x r : Nat} (hx : 0 < x)
    (hr : r ∣ x) (hrm : r ∣ m) (hr2 : 2 ≤ r) :
    strip m x < x := by
  have hs := strip_spec m x hx
  have hle := Nat.le_of_dvd hx hs.2.1
  by_cases he : strip m x = x
  · have hc := hs.2.2.1
    rw [he] at hc
    have hg := Nat.dvd_gcd hr hrm
    rw [hc] at hg
    have hh := Nat.le_of_dvd (by decide : 0 < 1) hg
    omega
  · omega

/-- Exhaustion certificate: an exhausted hit cannot supply any nonunit
factor to a later actual selected owner. -/
theorem no_future_of_exhausted {n a d t p q : Nat} {sel : Nat → Bool}
    (h : Greedy n sel) (ha : sel a = true) (ht : sel t = true)
    (had : a < d) (hdt : d < t) (hq : 2 ≤ q)
    (hqa : q ∣ n-a) (hqd : q ∣ n-d)
    (hex : liveCofactor n sel q d = 1)
    (hp : 2 ≤ p) (hpd : p ∣ n-d) (hpt : p ∣ n-t) : False := by
  have hpq := delayed_factor_coprime h ha ht (by omega : a < t) hpt hqa
  have hd := delayed_survives h ht hdt (by omega : 0 < q) hpd hqd hpt hpq
  rw [hex] at hd
  have hh := Nat.le_of_dvd (by decide : 0 < 1) hd
  omega

/-- Offset 1 really is selected at any nontrivial anchored endpoint. -/
theorem first_selected {n : Nat} {sel : Nat → Bool}
    (h : Greedy n sel) (hn : 1 < n) : sel 1 = true := by
  apply (h 1).mpr
  refine ⟨by decide,hn,?_,?_⟩
  · unfold Nat.Coprime
    let g := Nat.gcd (n-1) n
    have hdiv : g ∣ 1 := by
      have hh := Nat.dvd_sub (Nat.gcd_dvd_right (n-1) n)
        (Nat.gcd_dvd_left (n-1) n)
      rwa [show n-(n-1)=1 by omega] at hh
    have hg := Nat.le_of_dvd (by decide : 0 < 1) hdiv
    have hpos := Nat.gcd_pos_of_pos_right (n-1) (by omega : 0 < n)
    change 0 < g at hpos
    change g = 1
    omega
  · intro b hb hbs
    have hh := ((h b).mp hbs).1
    omega

/-- Every earlier selected mark divides the exact reserve product. -/
theorem earlier_mark_dvd_reserve {n d b : Nat} {sel : Nat → Bool}
    (hb : b < d) (hs : sel b = true) : n-b ∣ reserve n sel d := by
  unfold reserve
  have hm : n-b ∈ (((List.range d).filter sel).map fun b => n-b) := by
    apply List.mem_map.mpr
    exact ⟨b,List.mem_filter.mpr ⟨List.mem_range.mpr hb,hs⟩,rfl⟩
  exact Nat.dvd_trans (dvd_prod_of_mem hm (Nat.dvd_refl _))
    (Nat.dvd_mul_left _ _)

/-- Concrete strict-middle improvement in every genuine greedy scan at
n=1000: q=3 is owned by offset 1; at d=19 another power of 3 must be
removed from the raw cofactor 327. No computational scan assumption. -/
theorem actual_middle_strict {sel : Nat → Bool} (h : Greedy 1000 sel) :
    sel 1 = true ∧ sel 19 = false ∧ Nat.Coprime (1000-19) 1000 ∧
    19*19 < 1000 ∧ liveCofactor 1000 sel 3 19 < 327 := by
  have h1 := first_selected h (by decide)
  have h19 := actual_hit_rejected h h1 (by decide : 1 < 19)
    (by decide : 2 ≤ 3) (by decide : 3 ∣ 1000-1) (by decide : 3 ∣ 1000-19)
  refine ⟨h1,h19,by decide,by decide,?_⟩
  have hr := Nat.dvd_trans (by decide : 3 ∣ 1000-1)
    (earlier_mark_dvd_reserve (by decide : 1 < 19) h1)
  unfold liveCofactor
  change strip (reserve 1000 sel 19) 327 < 327
  exact strip_strict_of_reserved (by decide : 0 < 327)
    (by decide : 3 ∣ 327) hr (by decide : 2 ≤ 3)

/-- Exact regression: repeated gcd removal is essential; one gcd would
leave a factor of 3. Prime 7 is preserved. -/
theorem strip_control : strip 6 189 = 7 ∧ 189 / Nat.gcd 189 6 = 63 := by decide

#print axioms stripFuel_spec
#print axioms strip_spec
#print axioms future_coprime_reserve
#print axioms cofactor_formula
#print axioms delayed_survives
#print axioms live_mem
#print axioms live_product_dvd_raw
#print axioms live_product_pos
#print axioms greedy_depleted_capacity
#print axioms strip_dvd_iff
#print axioms reserve_divisor_budget
#print axioms strip_strict_of_reserved
#print axioms no_future_of_exhausted
#print axioms first_selected
#print axioms earlier_mark_dvd_reserve
#print axioms actual_middle_strict
#print axioms strip_control

end Erdos460.ReuseCapacity
