import Init

namespace MiddleDelay

def Prime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem prime_factor (m : Nat) (hm : 1 < m) :
    ∃ p, Prime p ∧ p ∣ m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : Prime m
    · exact ⟨m,h,Nat.dvd_refl m⟩
    · have hex : ∃ d, d ∣ m ∧ d ≠ 1 ∧ d ≠ m := by
        classical
        by_cases hex : ∃ d, d ∣ m ∧ d ≠ 1 ∧ d ≠ m
        · exact hex
        · exfalso
          apply h
          refine ⟨by omega, fun d hd => ?_⟩
          by_cases h1 : d = 1
          · exact Or.inl h1
          · by_cases h2 : d = m
            · exact Or.inr h2
            · exact False.elim (hex ⟨d,hd,h1,h2⟩)
      obtain ⟨d,hd,h1,h2⟩ := hex
      have hle := Nat.le_of_dvd (by omega : 0 < m) hd
      have hd0 : d ≠ 0 := by
        intro h0
        subst d
        simp at hd
        omega
      obtain ⟨p,hp,hpd⟩ := ih d (by omega) (by omega)
      exact ⟨p,hp,Nat.dvd_trans hpd hd⟩

theorem common_prime {m k : Nat} (hm : 0 < m)
    (h : ¬ Nat.Coprime m k) : ∃ p, Prime p ∧ p ∣ m ∧ p ∣ k := by
  have hpos := Nat.gcd_pos_of_pos_left k hm
  have hg : 1 < Nat.gcd m k := by
    unfold Nat.Coprime at h
    omega
  obtain ⟨p,hp,hd⟩ := prime_factor _ hg
  exact ⟨p,hp,Nat.dvd_trans hd (Nat.gcd_dvd_left _ _),
    Nat.dvd_trans hd (Nat.gcd_dvd_right _ _)⟩

theorem not_coprime {m k p : Nat} (hp : Prime p)
    (hm : p ∣ m) (hk : p ∣ k) : ¬ Nat.Coprime m k := by
  intro hc
  have hg := Nat.dvd_gcd hm hk
  rw [hc.gcd_eq_one,Nat.dvd_one] at hg
  have := hp.1
  omega

theorem distinct_prime_coprime {p r : Nat} (hp : Prime p) (hr : Prime r)
    (hne : r ≠ p) : Nat.Coprime r p := by
  by_cases hc : Nat.Coprime r p
  · exact hc
  · obtain ⟨s,hs,hsr,hsp⟩ := common_prime (by have := hr.1; omega) hc
    have h₁ : s = r := (hr.2 s hsr).resolve_left (by have := hs.1; omega)
    have h₂ : s = p := (hp.2 s hsp).resolve_left (by have := hs.1; omega)
    exact False.elim (hne (h₁.symm.trans h₂))

/-- Exact anchored scan, with the strict positive cutoff. -/
def Scan (n : Nat) (B : Nat → Prop) : Prop :=
  (∀ a, B a → 0 < a ∧ a < n) ∧
  ∀ a, 0 < a → a < n →
    (B a ↔ Nat.Coprime (n-a) n ∧
      ∀ b, B b → b < a → Nat.Coprime (n-a) (n-b))

def Anchored (n Y : Nat) : Prop :=
  ∀ r, Prime r → r ≤ Y → r ∣ n

theorem factor_large {n Y a r : Nat} (hA : Anchored n Y)
    (he : Nat.Coprime (n-a) n) (hr : Prime r) (hd : r ∣ n-a) :
    Y < r := by
  by_cases h : r ≤ Y
  · exact False.elim (not_coprime hr hd (hA r hr h) he)
  · omega

theorem selected_coprime {n : Nat} {B : Nat → Prop} (hS : Scan n B)
    {a b : Nat} (ha : B a) (hb : B b) (hlt : a < b) :
    Nat.Coprime (n-b) (n-a) :=
  ((hS.2 b (hS.1 b hb).1 (hS.1 b hb).2).mp hb).2 a ha hlt

/-- All earlier positive hits in the residue class of a prime acquired at
    b are rejected. If a hit is anchor-eligible it has an actual earlier
    owner for a different prime, necessarily greater than the anchor cutoff. -/
theorem delayed_hit_witness {n Y b p j : Nat} {B : Nat → Prop}
    (hS : Scan n B) (hA : Anchored n Y)
    (hb : B b) (hp : Prime p) (hpb : p ∣ n-b)
    (hj : 0 < j) (hjb : j*p < b)
    (hel : Nat.Coprime (n-(b-j*p)) n) :
    ¬ B (b-j*p) ∧
      ∃ r c, Prime r ∧ Y < r ∧ r ≠ p ∧ B c ∧ c < b-j*p ∧
        r ∣ n-(b-j*p) ∧ r ∣ n-c := by
  have hpp := hp.1
  have hbn := (hS.1 b hb).2
  have hmul : 0 < j*p := Nat.mul_pos hj (by omega)
  have hlt : b-j*p < b := by omega
  have hpa : p ∣ n-(b-j*p) := by
    have he : n-(b-j*p) = (n-b)+j*p := by omega
    rw [he]
    exact Nat.dvd_add hpb (Nat.dvd_mul_left p j)
  have hrej : ¬ B (b-j*p) := fun ha =>
    not_coprime hp hpb hpa (selected_coprime hS ha hb hlt)
  have hex : ∃ c, B c ∧ c < b-j*p ∧ ¬ Nat.Coprime (n-(b-j*p)) (n-c) := by
    classical
    by_cases hex : ∃ c, B c ∧ c < b-j*p ∧ ¬ Nat.Coprime (n-(b-j*p)) (n-c)
    · exact hex
    · exfalso
      refine hrej ((hS.2 _ (by omega) (by omega)).mpr ⟨hel,?_⟩)
      intro c hc hlt
      by_cases hco : Nat.Coprime (n-(b-j*p)) (n-c)
      · exact hco
      · exact False.elim (hex ⟨c,hc,hlt,hco⟩)
  obtain ⟨c,hc,hca,hnc⟩ := hex
  obtain ⟨r,hr,hra,hrc⟩ := common_prime (by omega) hnc
  have hne : r ≠ p := by
    intro he
    subst r
    exact not_coprime hp hpb hrc (selected_coprime hS hc hb (by omega))
  exact ⟨hrej,r,c,hr,factor_large hA hel hr hra,hne,hc,hca,hra,hrc⟩

/-- Two hits at distinct indices at distance <=Y cannot use the same
    nonanchor blocking prime r>Y distinct from the delayed prime p. -/
theorem short_index_injective {n b p r i j Y : Nat}
    (hbn : b < n) (hp : Prime p) (hr : Prime r) (hne : r ≠ p)
    (hi : i*p < b) (hj : j*p < b) (hij : i < j) (hspan : j-i ≤ Y)
    (hY : Y < r)
    (hri : r ∣ n-(b-i*p)) (hrj : r ∣ n-(b-j*p)) : False := by
  have hdiff : (n-(b-j*p))-(n-(b-i*p)) = (j-i)*p := by
    have hle : i*p ≤ j*p := Nat.mul_le_mul_right p (by omega)
    rw [Nat.sub_mul]
    omega
  have hd : r ∣ (j-i)*p := hdiff ▸ Nat.dvd_sub hrj hri
  have hdiv := (distinct_prime_coprime hp hr hne).dvd_of_dvd_mul_right hd
  have hle := Nat.le_of_dvd (by omega : 0 < j-i) hdiv
  omega

/-- A short interval of eligible earlier hits forces at least one distinct
    already-acquired nonanchor prime per hit. This makes no assumption
    that rejected offsets have unique witnesses. -/
theorem short_block_distinct {n b p Y : Nat} {J : List Nat} {f : Nat → Nat}
    (hbn : b < n) (hp : Prime p) (hnd : J.Nodup)
    (hspan : ∀ i ∈ J, ∀ j ∈ J, i < j → j-i ≤ Y)
    (hJ : ∀ j ∈ J, j*p < b)
    (hf : ∀ j ∈ J, Prime (f j) ∧ Y < f j ∧ f j ≠ p ∧
      f j ∣ n-(b-j*p)) : (J.map f).Nodup := by
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp hnd)
  intro i j hi hj hne he
  have hfi := hf i hi
  have hfj := hf j hj
  by_cases hlt : i < j
  · exact short_index_injective hbn hp hfi.1 hfi.2.2.1
      (hJ i hi) (hJ j hj) hlt (hspan i hi j hj hlt) hfi.2.1
      hfi.2.2.2 (he ▸ hfj.2.2.2)
  · have hjlt : j < i := by omega
    exact short_index_injective hbn hp hfj.1 hfj.2.2.1
      (hJ j hj) (hJ i hi) hjlt (hspan j hj i hi hjlt) hfj.2.1
      hfj.2.2.2 (he ▸ hfi.2.2.2)

/-- Exact acceptance certificate for an arbitrarily delayed prime whose
    earlier hits are all anchor-ineligible, and whose owner has no other
    prime factor small enough to block it. The residue construction is
    separate from this theorem. -/
theorem anchor_only_delay_accepts {n b p : Nat} {B : Nat → Prop}
    (hS : Scan n B) (hb0 : 0 < b) (hbn : b < n)
    (_hp : Prime p) (_hpb : p ∣ n-b)
    (hel : Nat.Coprime (n-b) n)
    (hsmall : ∀ r, Prime r → r ∣ n-b → r < b → r = p)
    (hprev : ∀ a, 0 < a → a < b → p ∣ n-a → ¬ Nat.Coprime (n-a) n) :
    B b := by
  apply (hS.2 b hb0 hbn).mpr
  refine ⟨hel,?_⟩
  intro a ha hab
  by_cases hc : Nat.Coprime (n-b) (n-a)
  · exact hc
  · obtain ⟨r,hr,hrb,hra⟩ := common_prime (by omega) hc
    have hgap : r ∣ (n-a)-(n-b) := Nat.dvd_sub hra hrb
    have hle := Nat.le_of_dvd (by omega : 0 < (n-a)-(n-b)) hgap
    have hrb' : r < b := by have := (hS.1 a ha).1; omega
    have he := hsmall r hr hrb hrb'
    subst r
    have ha0 := (hS.1 a ha).1
    exact False.elim (hprev a ha0 hab hra
      ((hS.2 a ha0 (hS.1 a ha).2).mp ha).1)

#print axioms prime_factor
#print axioms common_prime
#print axioms distinct_prime_coprime
#print axioms delayed_hit_witness
#print axioms short_index_injective
#print axioms short_block_distinct
#print axioms anchor_only_delay_accepts

/-- Actual prime-pool cardinality for a short block of eligible hits.
    The pool may include extra primes; it must include every eligible
    earlier owner witness. No assumption of unique blockers. -/
theorem short_block_budget {n Y b p : Nat} {B : Nat → Prop}
    (hS : Scan n B) (hA : Anchored n Y) (hb : B b)
    (hp : Prime p) (hpb : p ∣ n-b)
    (J R : List Nat) (hnd : J.Nodup)
    (hspan : ∀ i ∈ J, ∀ j ∈ J, i < j → j-i ≤ Y)
    (hJ : ∀ j ∈ J, 0 < j ∧ j*p < b ∧ Nat.Coprime (n-(b-j*p)) n)
    (hR : ∀ r c, Prime r → Y < r → r ≠ p → B c → c < b →
      r ∣ n-c → r ∈ R) : J.length ≤ R.length := by
  classical
  have hex : ∀ j ∈ J, ∃ r, r ∈ R ∧ Prime r ∧ Y < r ∧ r ≠ p ∧
      r ∣ n-(b-j*p) := by
    intro j hj
    obtain ⟨hpos,hlt,hel⟩ := hJ j hj
    obtain ⟨_,r,c,hr,hY,hne,hc,hca,hra,hrc⟩ :=
      delayed_hit_witness hS hA hb hp hpb hpos hlt hel
    exact ⟨r,hR r c hr hY hne hc (by omega) hrc,hr,hY,hne,hra⟩
  let f (j : Nat) : Nat := if hj : j ∈ J then Classical.choose (hex j hj) else 0
  have hf : ∀ j ∈ J, f j ∈ R ∧ Prime (f j) ∧ Y < f j ∧
      f j ≠ p ∧ f j ∣ n-(b-j*p) := by
    intro j hj
    simpa only [f,dite_eq_left hj] using Classical.choose_spec (hex j hj)
  have hn := short_block_distinct (hS.1 b hb).2 hp hnd hspan
    (fun j hj => (hJ j hj).2.1) (fun j hj => (hf j hj).2)
  have hsub : J.map f ⊆ R := by
    intro r hr
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hr
    exact (hf j hj).1
  simpa only [List.length_map] using hn.length_le_of_subset hsub

/-- The parity prime. -/
theorem prime_two : Prime 2 := by
  refine ⟨by decide,?_⟩
  intro d hd
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
  have hd0 : d ≠ 0 := by
    intro h
    subst d
    simp at hd
  omega

/-- Every eligible positive offset greater than one is at least q. -/
theorem eligible_ge_q {n q a : Nat} (hA : Anchored n (q-1))
    (ha : 1 < a) (_han : a < n) (hel : Nat.Coprime (n-a) n) : q ≤ a := by
  obtain ⟨r,hr,hra⟩ := prime_factor a ha
  by_cases h : a < q
  · have hle := Nat.le_of_dvd (by omega : 0 < a) hra
    have hrn := hA r hr (by omega)
    exact False.elim (not_coprime hr (Nat.dvd_sub hrn hra) hrn hel)
  · omega

theorem eligible_odd {n q a : Nat} (hq : 3 ≤ q)
    (hA : Anchored n (q-1)) (_han : a < n)
    (hel : Nat.Coprime (n-a) n) : a % 2 = 1 := by
  have hn := hA 2 prime_two (by omega)
  have hnmod := Nat.mod_eq_zero_of_dvd hn
  by_cases h : a % 2 = 0
  · exact False.elim (not_coprime prime_two
      (Nat.dvd_sub hn (Nat.dvd_of_mod_eq_zero h)) hn hel)
  · omega

/-- Two anchor-eligible offsets below 3q can collide only with offset 1,
    and their difference must be twice a prime at least q. -/
theorem three_q_collision {n q a b : Nat}
    (hq : 3 ≤ q) (hA : Anchored n (q-1))
    (hb0 : 0 < b) (hba : b < a) (han : a < n) (haq : a < 3*q)
    (hea : Nat.Coprime (n-a) n) (heb : Nat.Coprime (n-b) n)
    (hc : ¬ Nat.Coprime (n-a) (n-b)) :
    ∃ r, Prime r ∧ q ≤ r ∧ b = 1 ∧ a = 2*r+1 ∧ r ∣ n-1 := by
  obtain ⟨r,hr,hra,hrb⟩ := common_prime (by omega) hc
  have hrq : q ≤ r := by
    have := factor_large hA hea hr hra
    omega
  have hao := eligible_odd hq hA han hea
  have hbo := eligible_odd hq hA (by omega) heb
  have h2 : 2 ∣ a-b := Nat.dvd_of_mod_eq_zero (by omega)
  have hgap : r ∣ a-b := by
    have he : (n-b)-(n-a) = a-b := by omega
    rw [← he]
    exact Nat.dvd_sub hrb hra
  have hc2 := distinct_prime_coprime hr prime_two (by omega)
  have hmul := hc2.mul_dvd_of_dvd_of_dvd h2 hgap
  have hle := Nat.le_of_dvd (by omega : 0 < a-b) hmul
  have hb1 : b = 1 := by
    by_cases h : 1 < b
    · have := eligible_ge_q hA h (by omega) heb
      omega
    · omega
  obtain ⟨k,hk⟩ := hmul
  have hk0 : 0 < k := by
    by_cases h : k = 0
    · simp [h] at hk
      omega
    · omega
  have hk1 : k = 1 := by
    by_cases h : k = 1
    · exact h
    · have htwo : 2 ≤ k := by omega
      have hh := Nat.mul_le_mul_left (2*r) htwo
      omega
  rw [hk1,Nat.mul_one] at hk
  exact ⟨r,hr,hrq,hb1,by omega,by simpa only [hb1] using hrb⟩

theorem one_selected {n : Nat} {B : Nat → Prop} (hS : Scan n B)
    (hn : 1 < n) : B 1 := by
  apply (hS.2 1 (by decide) hn).mpr
  refine ⟨?_,?_⟩
  · by_cases h : Nat.Coprime (n-1) n
    · exact h
    · obtain ⟨r,hr,hr1,hrn⟩ := common_prime (by omega) h
      have hd : r ∣ n-(n-1) := Nat.dvd_sub hrn hr1
      have he : n-(n-1) = 1 := by omega
      rw [he,Nat.dvd_one] at hd
      have := hr.1
      omega
  · intro b hb hlt
    have := (hS.1 b hb).1
    omega

/-- Exact extended first-window theorem: up to (but excluding) 3q,
    the anchor and owner 1 are the only possible obstructions.
    The extra exclusions are precisely the prime-indexed 2r+1 hits. -/
theorem three_q_acceptance {n q a : Nat} {B : Nat → Prop}
    (hS : Scan n B) (hq : 3 ≤ q) (hA : Anchored n (q-1))
    (ha : 1 < a) (han : a < n) (haq : a < 3*q) :
    B a ↔ Nat.Coprime (n-a) n ∧
      ¬ (∃ r, Prime r ∧ q ≤ r ∧ a = 2*r+1 ∧ r ∣ n-1) := by
  constructor
  · intro hb
    have hel := ((hS.2 a (by omega) han).mp hb).1
    refine ⟨hel,?_⟩
    rintro ⟨r,hr,_,he,hrn⟩
    have hrm : r ∣ n-a := by
      have hh : n-a = (n-1)-2*r := by omega
      rw [hh]
      exact Nat.dvd_sub hrn (Nat.dvd_mul_left r 2)
    exact not_coprime hr hrm hrn (selected_coprime hS (one_selected hS (by omega)) hb ha)
  · rintro ⟨hel,hno⟩
    apply (hS.2 a (by omega) han).mpr
    refine ⟨hel,?_⟩
    intro b hb hba
    by_cases hc : Nat.Coprime (n-a) (n-b)
    · exact hc
    · have hbe := ((hS.2 b (hS.1 b hb).1 (hS.1 b hb).2).mp hb).1
      obtain ⟨r,hr,hrq,_,he,hrn⟩ :=
        three_q_collision hq hA (hS.1 b hb).1 hba han haq hel hbe hc
      exact False.elim (hno ⟨r,hr,hrq,he,hrn⟩)

#print axioms short_block_budget
#print axioms three_q_collision
#print axioms three_q_acceptance

/-- Concrete K=2 anchor-only delayed acquisition (n=53^6+131).
    The finite eligibility check is evaluated in the Lean kernel. -/
theorem delay_two_fixture {B : Nat → Prop} (hS : Scan 22164361260 B) :
    B 131 ∧ 53 ∣ 22164361260-131 ∧ ¬ B 25 ∧ ¬ B 78 := by
  have hcheck : ∀ a : Fin 131, 0 < a.val →
      Nat.Coprime (22164361260-a.val) 22164361260 →
      Nat.Coprime (22164361260-131) (22164361260-a.val) := by
    decide
  have hacc : B 131 := by
    apply (hS.2 131 (by decide) (by decide)).mpr
    refine ⟨by decide,?_⟩
    intro a ha hlt
    have ha0 := (hS.1 a ha).1
    have hel := ((hS.2 a ha0 (hS.1 a ha).2).mp ha).1
    exact hcheck ⟨a,hlt⟩ ha0 hel
  refine ⟨hacc,by decide,?_,?_⟩
  · intro h
    have hc := ((hS.2 25 (by decide) (by decide)).mp h).1
    exact (by decide : ¬ Nat.Coprime (22164361260-25) 22164361260) hc
  · intro h
    have hc := ((hS.2 78 (by decide) (by decide)).mp h).1
    exact (by decide : ¬ Nat.Coprime (22164361260-78) 22164361260) hc

#print axioms delay_two_fixture

end MiddleDelay
