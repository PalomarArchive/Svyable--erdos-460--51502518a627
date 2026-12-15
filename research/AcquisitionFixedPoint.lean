import Init

/-! Definition-zero model for the strict anchored Erdős 460 process.
The sentinel n means "not acquired in the strict prefix".
No Mathlib or analytic results are assumed. -/
namespace Erdos460.Acquisition

/-- Elementary primality predicate, to keep the equivalence core-only. -/
def Prime (p : Nat) : Prop :=
  1 < p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

theorem prime_factor {m : Nat} (hm : 1 < m) :
    ∃ p, Prime p ∧ p ∣ m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : Prime m
    · exact ⟨m,h,Nat.dvd_refl m⟩
    · classical
      have hex : ∃ d, d ∣ m ∧ d ≠ 1 ∧ d ≠ m := by
        by_cases he : ∃ d, d ∣ m ∧ d ≠ 1 ∧ d ≠ m
        · exact he
        · exact False.elim (h ⟨hm, fun d hd => by
            by_cases h1 : d = 1
            · exact Or.inl h1
            · by_cases h2 : d = m
              · exact Or.inr h2
              · exact False.elim (he ⟨d,hd,h1,h2⟩)⟩)
      obtain ⟨d,hd,h1,h2⟩ := hex
      have hd0 : d ≠ 0 := by
        intro h0
        subst d
        simp at hd
        omega
      have hle := Nat.le_of_dvd (by omega : 0 < m) hd
      obtain ⟨p,hp,hpd⟩ := ih d (by omega) (by omega)
      exact ⟨p,hp,Nat.dvd_trans hpd hd⟩

theorem coprime_iff_no_common_prime {m k : Nat} (hm : 0 < m) :
    Nat.Coprime m k ↔ ∀ p, Prime p → p ∣ m → ¬ p ∣ k := by
  constructor
  · intro hc p hp hpm hpk
    exact Nat.not_coprime_of_dvd_of_dvd hp.1 hpm hpk hc
  · intro h
    by_cases hc : Nat.Coprime m k
    · exact hc
    · have hgpos := Nat.gcd_pos_of_pos_left k hm
      change Nat.gcd m k ≠ 1 at hc
      obtain ⟨p,hp,hpd⟩ := prime_factor (by omega : 1 < Nat.gcd m k)
      exact False.elim (h p hp
        (Nat.dvd_trans hpd (Nat.gcd_dvd_left m k))
        (Nat.dvd_trans hpd (Nat.gcd_dvd_right m k)))

/-- Anchor zero is included, strictly below n. It has zero acquisition
weight by convention, not reciprocal 1/0. -/
def Greedy (n : Nat) (S : Nat → Prop) : Prop :=
  ∀ d, S d ↔ d < n ∧ ∀ a, a < d → S a → Nat.Coprime (n-d) (n-a)

/-- No earlier selected owner of any prime dividing the current mark. -/
def Fresh (n : Nat) (tau : Nat → Nat) (d : Nat) : Prop :=
  d < n ∧ ∀ p, Prime p → p ∣ n-d → d ≤ tau p

/-- Exact self-consistency: each prime has at most one owner; its owner
is precisely a fresh offset incident to it. Nonprimes are canonicalized
to n, so equality of complete schedules has a literal meaning. -/
structure Schedule (n : Nat) (tau : Nat → Nat) : Prop where
  bounded : ∀ p, tau p ≤ n
  nonprime : ∀ p, ¬ Prime p → tau p = n
  owns : ∀ p, Prime p → ∀ d, d < n →
    (tau p = d ↔ Fresh n tau d ∧ p ∣ n-d)

theorem greedy_zero {n : Nat} {S : Nat → Prop} (h : Greedy n S) (hn : 0 < n) :
    S 0 := (h 0).mpr ⟨hn, fun a ha => by omega⟩

theorem greedy_pairwise {n : Nat} {S : Nat → Prop} (h : Greedy n S)
    {a b : Nat} (ha : S a) (hb : S b) (hne : a ≠ b) :
    Nat.Coprime (n-a) (n-b) := by
  by_cases hab : a < b
  · exact ((h b).mp hb).2 a hab ha |>.symm
  · exact ((h a).mp ha).2 b (by omega) hb

theorem unique_owner {n : Nat} {S : Nat → Prop} (h : Greedy n S)
    {p a b : Nat} (hp : Prime p) (ha : S a) (hb : S b)
    (hpa : p ∣ n-a) (hpb : p ∣ n-b) : a = b := by
  by_cases he : a = b
  · exact he
  · exact False.elim (Nat.not_coprime_of_dvd_of_dvd hp.1 hpa hpb
      (greedy_pairwise h ha hb he))

/-- The canonical owner, with sentinel n when no prime owner exists. -/
noncomputable def owner (n : Nat) (S : Nat → Prop) (p : Nat) : Nat :=
  open Classical in
  if h : Prime p ∧ ∃ d, S d ∧ p ∣ n-d then Classical.choose h.2 else n

theorem owner_spec {n : Nat} {S : Nat → Prop} (h : Greedy n S)
    {p d : Nat} (hp : Prime p) (hd : d < n) :
    owner n S p = d ↔ S d ∧ p ∣ n-d := by
  classical
  unfold owner
  split
  · rename_i he
    have hh := Classical.choose_spec he.2
    constructor
    · intro hEq
      rw [hEq] at hh
      exact hh
    · intro hs
      exact unique_owner h hp hh.1 hs.1 hh.2 hs.2
  · rename_i he
    constructor
    · intro heq
      omega
    · intro hs
      exact False.elim (he ⟨hp,d,hs⟩)

theorem owner_bounded {n : Nat} {S : Nat → Prop} (h : Greedy n S) (p : Nat) :
    owner n S p ≤ n := by
  classical
  unfold owner
  split
  · rename_i he
    have hs := (h _).mp (Classical.choose_spec he.2).1
    omega
  · omega

/-- Exact reconstruction of the greedy set from its acquisition times. -/
theorem greedy_iff_fresh {n : Nat} {S : Nat → Prop} (h : Greedy n S) (d : Nat) :
    S d ↔ Fresh n (owner n S) d := by
  constructor
  · intro hs
    have hd := ((h d).mp hs).1
    refine ⟨hd, ?_⟩
    intro p hp hpd
    have hh := (owner_spec h hp hd).mpr ⟨hs,hpd⟩
    omega
  · rintro ⟨hd,hfresh⟩
    apply (h d).mpr
    refine ⟨hd, ?_⟩
    intro a ha hsa
    apply (coprime_iff_no_common_prime (by omega : 0 < n-d)).mpr
    intro p hp hpd hpa
    have he := (owner_spec h hp (by omega : a < n)).mpr ⟨hsa,hpa⟩
    have hh := hfresh p hp hpd
    omega

theorem greedy_to_schedule {n : Nat} {S : Nat → Prop} (h : Greedy n S) :
    Schedule n (owner n S) := by
  constructor
  · exact owner_bounded h
  · intro p hp
    classical
    unfold owner
    split
    · rename_i he
      exact False.elim (hp he.1)
    · rfl
  · intro p hp d hd
    rw [owner_spec h hp hd, greedy_iff_fresh h d]

/-- Converse, with no extra assumptions about the distribution of owners. -/
theorem schedule_to_greedy {n : Nat} {tau : Nat → Nat} (h : Schedule n tau) :
    Greedy n (Fresh n tau) := by
  intro d
  constructor
  · intro hd
    refine ⟨hd.1, ?_⟩
    intro a ha hfa
    have hdn := hd.1
    apply (coprime_iff_no_common_prime (by omega : 0 < n-d)).mpr
    intro p hp hpd hpa
    have he := (h.owns p hp a hfa.1).mpr ⟨hfa,hpa⟩
    have hh := hd.2 p hp hpd
    omega
  · rintro ⟨hd,hprev⟩
    refine ⟨hd, ?_⟩
    intro p hp hpd
    by_cases hh : d ≤ tau p
    · exact hh
    · have ht : tau p < d := by omega
      obtain ⟨hf,hpt⟩ := (h.owns p hp (tau p) (by omega)).mp rfl
      exact False.elim ((coprime_iff_no_common_prime (by omega : 0 < n-d)).mp
        (hprev (tau p) ht hf) p hp hpd hpt)

/-- Independent well-founded construction: not defined via the owner function. -/
def selected (n d : Nat) : Prop :=
  d < n ∧ ∀ a, (ha : a < d) → selected n a → Nat.Coprime (n-d) (n-a)
termination_by d

theorem selected_greedy (n : Nat) : Greedy n (selected n) := by
  intro d
  rw [selected]

theorem greedy_unique {n : Nat} {S T : Nat → Prop} (hS : Greedy n S)
    (hT : Greedy n T) : S = T := by
  funext d
  apply propext
  induction d using Nat.strongRecOn with
  | ind d ih =>
    rw [hS d,hT d]
    constructor
    · rintro ⟨hd,h⟩
      exact ⟨hd,fun a ha ht => h a ha ((ih a ha).mpr ht)⟩
    · rintro ⟨hd,h⟩
      exact ⟨hd,fun a ha hs => h a ha ((ih a ha).mp hs)⟩

theorem schedule_eq_owner {n : Nat} {tau : Nat → Nat} (h : Schedule n tau) :
    tau = owner n (Fresh n tau) := by
  funext p
  by_cases hp : Prime p
  · by_cases ht : tau p < n
    · exact ((owner_spec (schedule_to_greedy h) hp ht).mpr
        ((h.owns p hp (tau p) ht).mp rfl)).symm
    · have he : tau p = n := by have := h.bounded p; omega
      have hb := owner_bounded (schedule_to_greedy h) p
      by_cases ho : owner n (Fresh n tau) p < n
      · have hh := (owner_spec (schedule_to_greedy h) hp ho).mp rfl
        have heq := (h.owns p hp _ ho).mpr hh
        omega
      · omega
  · rw [h.nonprime p hp]
    classical
    unfold owner
    split
    · rename_i he
      exact False.elim (hp he.1)
    · rfl

theorem schedule_unique {n : Nat} {tau sigma : Nat → Nat}
    (ht : Schedule n tau) (hs : Schedule n sigma) : tau = sigma := by
  have he := greedy_unique (schedule_to_greedy ht) (schedule_to_greedy hs)
  rw [schedule_eq_owner ht, schedule_eq_owner hs, he]

theorem schedule_exists_unique (n : Nat) :
    ∃ tau, Schedule n tau ∧ ∀ sigma, Schedule n sigma → sigma = tau := by
  let tau := owner n (selected n)
  have ht : Schedule n tau := greedy_to_schedule (selected_greedy n)
  exact ⟨tau,ht,fun sigma hs => schedule_unique hs ht⟩

/-- Every prime at most n is acquired by the deadline n-p: if its own
prime mark is not selected, it must have an earlier owner of that prime. -/
theorem prime_deadline {n p : Nat} {tau : Nat → Nat}
    (h : Schedule n tau) (hp : Prime p) (hpn : p ≤ n) :
    tau p ≤ n-p := by
  have hd : n-p < n := by have := hp.1; omega
  by_cases ht : tau p ≤ n-p
  · exact ht
  · have hf : Fresh n tau (n-p) := by
      refine ⟨hd, ?_⟩
      intro q hq hqd
      have htr : n-(n-p)=p := by omega
      rw [htr] at hqd
      rcases hp.2 q hqd with hq1 | hqp
      · have := hq.1
        omega
      · subst q
        omega
    have hpdiv : p ∣ n-(n-p) := by
      rw [show n-(n-p)=p by omega]
      exact Nat.dvd_refl p
    have he := (h.owns p hp _ hd).mpr ⟨hf,hpdiv⟩
    omega

theorem anchor_owner {n p : Nat} {tau : Nat → Nat}
    (h : Schedule n tau) (hn : 0 < n) (hp : Prime p) :
    tau p = 0 ↔ p ∣ n := by
  rw [h.owns p hp 0 hn]
  simp [Fresh,hn]

theorem unit_mark_selected {n : Nat} {tau : Nat → Nat}
    (hn : 0 < n) : Fresh n tau (n-1) := by
  refine ⟨by omega, ?_⟩
  intro p hp hpd
  rw [show n-(n-1)=1 by omega, Nat.dvd_one] at hpd
  have := hp.1
  omega

#print axioms prime_factor
#print axioms coprime_iff_no_common_prime
#print axioms greedy_iff_fresh
#print axioms greedy_to_schedule
#print axioms schedule_to_greedy
#print axioms schedule_exists_unique
#print axioms prime_deadline
#print axioms anchor_owner
#print axioms unit_mark_selected

/-- An owner-only ledger. These three arithmetic constraints eliminate
the selected-set variable. Coverage includes self-ownership at time d,
while synchrony prevents incompatible co-owners. -/
structure Ledger (n : Nat) (tau : Nat → Nat) : Prop where
  bounded : ∀ p, tau p ≤ n
  nonprime : ∀ p, ¬ Prime p → tau p = n
  incidence : ∀ p, Prime p → tau p < n → p ∣ n-tau p
  synchrony : ∀ p q, Prime p → Prime q → tau p < n →
    q ∣ n-tau p → tau q = tau p
  coverage : ∀ d, d < n → 1 < n-d →
    ∃ p, Prime p ∧ p ∣ n-d ∧ tau p ≤ d

theorem schedule_to_ledger {n : Nat} {tau : Nat → Nat} (h : Schedule n tau) :
    Ledger n tau := by
  refine ⟨h.bounded,h.nonprime,?_,?_,?_⟩
  · intro p hp ht
    exact ((h.owns p hp _ ht).mp rfl).2
  · intro p q hp hq ht hqd
    exact (h.owns q hq _ ht).mpr ⟨((h.owns p hp _ ht).mp rfl).1,hqd⟩
  · intro d hd hm
    classical
    by_cases hf : Fresh n tau d
    · obtain ⟨p,hp,hpd⟩ := prime_factor hm
      exact ⟨p,hp,hpd,by have := (h.owns p hp d hd).mpr ⟨hf,hpd⟩; omega⟩
    · by_cases he : ∃ p, Prime p ∧ p ∣ n-d ∧ tau p < d
      · obtain ⟨p,hp,hpd,ht⟩ := he
        exact ⟨p,hp,hpd,by omega⟩
      · exact False.elim (hf ⟨hd,fun p hp hpd => by
          by_cases ht : d ≤ tau p
          · exact ht
          · exact False.elim (he ⟨p,hp,hpd,by omega⟩)⟩)

theorem ledger_to_schedule {n : Nat} {tau : Nat → Nat} (h : Ledger n tau) :
    Schedule n tau := by
  refine ⟨h.bounded,h.nonprime,?_⟩
  intro p hp d hd
  constructor
  · intro ht
    have hpt : tau p < n := by omega
    have hpd := h.incidence p hp hpt
    rw [ht] at hpd
    refine ⟨⟨hd,?_⟩,hpd⟩
    intro q hq hqd
    have hq' : q ∣ n-tau p := by rw [ht]; exact hqd
    have he := h.synchrony p q hp hq hpt hq'
    omega
  · rintro ⟨hf,hpd⟩
    have hm : 1 < n-d := by
      have hle := Nat.le_of_dvd (by omega : 0 < n-d) hpd
      have := hp.1
      omega
    obtain ⟨q,hq,hqd,ht⟩ := h.coverage d hd hm
    have he : tau q = d := by have := hf.2 q hq hqd; omega
    have hqt : tau q < n := by omega
    have hp' : p ∣ n-tau q := by rw [he]; exact hpd
    have h := h.synchrony q p hq hp hqt hp'
    omega

theorem schedule_iff_ledger {n : Nat} {tau : Nat → Nat} :
    Schedule n tau ↔ Ledger n tau :=
  ⟨schedule_to_ledger,ledger_to_schedule⟩

theorem ledger_exists_unique (n : Nat) :
    ∃ tau, Ledger n tau ∧ ∀ sigma, Ledger n sigma → sigma = tau := by
  obtain ⟨tau,ht,hu⟩ := schedule_exists_unique n
  exact ⟨tau,schedule_to_ledger ht,fun sigma hs => hu sigma (ledger_to_schedule hs)⟩

/-- The accepted set is precisely the distinct finite owner times, plus
the unit mark (which acquires no primes). The anchor is included here. -/
theorem fresh_iff_owner_or_unit {n d : Nat} {tau : Nat → Nat} (h : Ledger n tau)
    (hd : d < n) :
    Fresh n tau d ↔ n-d = 1 ∨ ∃ p, Prime p ∧ tau p = d := by
  have hs := ledger_to_schedule h
  constructor
  · intro hf
    by_cases hu : n-d = 1
    · exact Or.inl hu
    · obtain ⟨p,hp,hpd⟩ := prime_factor (by omega : 1 < n-d)
      exact Or.inr ⟨p,hp,(hs.owns p hp d hd).mpr ⟨hf,hpd⟩⟩
  · rintro (hu | ⟨p,hp,ht⟩)
    · have he : d = n-1 := by omega
      rw [he]
      exact unit_mark_selected (by omega)
    · exact ((hs.owns p hp d hd).mp ht).1

/-- If a prime has no owner yet at an earlier occurrence, the occurrence
must have a different prime strictly earlier, not just an arbitrary cover. -/
theorem delayed_predecessor {n d p : Nat} {tau : Nat → Nat} (h : Ledger n tau)
    (hd : d < n) (hp : Prime p) (hpd : p ∣ n-d) (ht : d < tau p) :
    ∃ q, Prime q ∧ q ≠ p ∧ q ∣ n-d ∧ tau q < d := by
  have hm : 1 < n-d := by
    have hle := Nat.le_of_dvd (by omega : 0 < n-d) hpd
    have := hp.1
    omega
  obtain ⟨q,hq,hqd,hqt⟩ := h.coverage d hd hm
  have hne : q ≠ p := by intro he; subst q; omega
  have hstrict : tau q < d := by
    by_cases he : tau q = d
    · have hq' : tau q < n := by omega
      have hp' : p ∣ n-tau q := by rw [he]; exact hpd
      have hh := h.synchrony q p hq hp hq' hp'
      omega
    · omega
  exact ⟨q,hq,hne,hqd,hstrict⟩

/-- Arithmetic form of the predecessor obligation: a delayed occurrence
must be paid by an earlier acquired distinct prime not exceeding the gap. -/
theorem delayed_gap {n d p : Nat} {tau : Nat → Nat} (h : Ledger n tau)
    (hd : d < n) (hp : Prime p) (hpd : p ∣ n-d) (ht : d < tau p) :
    ∃ q, Prime q ∧ q ≠ p ∧ q ∣ n-d ∧ tau q < d ∧ q ≤ d-tau q := by
  obtain ⟨q,hq,hne,hqd,hqt⟩ := delayed_predecessor h hd hp hpd ht
  have hqo := h.incidence q hq (by omega)
  have hgap := Nat.dvd_sub hqo hqd
  rw [show n-tau q-(n-d)=d-tau q by omega] at hgap
  exact ⟨q,hq,hne,hqd,hqt,Nat.le_of_dvd (by omega) hgap⟩

#print axioms schedule_iff_ledger
#print axioms ledger_exists_unique
#print axioms fresh_iff_owner_or_unit
#print axioms delayed_predecessor
#print axioms delayed_gap

/-- The translated-coordinate predicate is exactly Finite.Greedy true n
with Finset membership replaced by a predicate on natural marks. -/
structure TranslatedGreedy (n : Nat) (A : Nat → Prop) : Prop where
  inside : ∀ m, A m → 1 ≤ m ∧ m < n
  pairwise : ∀ m k, A m → A k → m ≠ k → Nat.Coprime m k
  anchored : ∀ m, A m → Nat.Coprime m n
  maximal : ∀ m, 1 ≤ m → m < n → Nat.Coprime m n →
    (∀ k, A k → m < k → Nat.Coprime m k) → A m

def withAnchor (n : Nat) (A : Nat → Prop) (d : Nat) : Prop :=
  d < n ∧ (d = 0 ∨ A (n-d))

def translated (n : Nat) (S : Nat → Prop) (m : Nat) : Prop :=
  1 ≤ m ∧ m < n ∧ S (n-m)

theorem translated_to_greedy {n : Nat} {A : Nat → Prop}
    (h : TranslatedGreedy n A) : Greedy n (withAnchor n A) := by
  intro d
  constructor
  · rintro ⟨hd,h0 | hA⟩
    · refine ⟨hd,?_⟩
      intro a ha _
      omega
    · refine ⟨hd,?_⟩
      intro a ha hsa
      rcases hsa.2 with h0 | hB
      · subst a
        simpa using h.anchored (n-d) hA
      · exact h.pairwise _ _ hA hB (by omega)
  · rintro ⟨hd,hprev⟩
    refine ⟨hd,?_⟩
    by_cases h0 : d = 0
    · exact Or.inl h0
    · apply Or.inr
      have ha : withAnchor n A 0 := ⟨by omega,Or.inl rfl⟩
      have hc := hprev 0 (by omega) ha
      simp only [Nat.sub_zero] at hc
      apply h.maximal (n-d) (by omega) (by omega) hc
      intro k hk hmk
      obtain ⟨hk1,hkn⟩ := h.inside k hk
      have he : n-(n-k) = k := by omega
      have hs : withAnchor n A (n-k) := ⟨by omega,Or.inr (by rw [he]; exact hk)⟩
      have hh := hprev (n-k) (by omega) hs
      rwa [he] at hh

theorem greedy_to_translated {n : Nat} {S : Nat → Prop} (h : Greedy n S) :
    TranslatedGreedy n (translated n S) := by
  constructor
  · intro m hm
    exact ⟨hm.1,hm.2.1⟩
  · intro m k hm hk hne
    have hm1 := hm.1
    have hmn := hm.2.1
    have hk1 := hk.1
    have hkn := hk.2.1
    have hc := greedy_pairwise h hm.2.2 hk.2.2 (by omega : n-m ≠ n-k)
    rwa [show n-(n-m)=m by omega,show n-(n-k)=k by omega] at hc
  · intro m hm
    have hm1 := hm.1
    have hmn := hm.2.1
    have h0 := greedy_zero h (by omega)
    have hc := greedy_pairwise h hm.2.2 h0 (by omega : n-m ≠ 0)
    rwa [show n-(n-m)=m by omega,Nat.sub_zero] at hc
  · intro m hm1 hmn hc hp
    refine ⟨hm1,hmn,(h (n-m)).mpr ⟨by omega,?_⟩⟩
    intro a ha hsa
    rw [show n-(n-m)=m by omega]
    by_cases h0 : a = 0
    · subst a
      simpa using hc
    · have ha1 : 1 ≤ n-a := by omega
      have han : n-a < n := by omega
      have htr : n-(n-a)=a := by omega
      apply hp (n-a) ⟨ha1,han,by rw [htr]; exact hsa⟩ (by omega)

theorem translated_round_trip {n : Nat} {A : Nat → Prop}
    (h : TranslatedGreedy n A) : translated n (withAnchor n A) = A := by
  funext m
  apply propext
  constructor
  · intro hm
    have hm1 := hm.1
    have hmn := hm.2.1
    rcases hm.2.2.2 with h0 | hA
    · omega
    · rwa [show n-(n-m)=m by omega] at hA
  · intro hm
    obtain ⟨hm1,hmn⟩ := h.inside m hm
    exact ⟨hm1,hmn,by
      refine ⟨by omega,Or.inr ?_⟩
      rwa [show n-(n-m)=m by omega]⟩

/-- Canonical cost support: each positive owner time is counted once.
The empty unit-mark fiber is represented explicitly. -/
noncomputable def costSupport (n : Nat) (tau : Nat → Nat) : List Nat :=
  open Classical in
  (List.range n).filter fun d =>
    decide (0 < d ∧ (n-d = 1 ∨ ∃ p, Prime p ∧ tau p = d))

noncomputable def greedySupport (n : Nat) (S : Nat → Prop) : List Nat :=
  open Classical in
  (List.range n).filter fun d => decide (0 < d ∧ S d)

/-- List equality, so any weight assigned to offsets (in particular 1/d)
has precisely the same summation support, without counting primes twice. -/
theorem cost_support_eq {n : Nat} {tau : Nat → Nat} (h : Ledger n tau) :
    costSupport n tau = greedySupport n (Fresh n tau) := by
  classical
  unfold costSupport greedySupport
  apply List.filter_congr
  intro d hd
  have hdn := List.mem_range.mp hd
  have he := fresh_iff_owner_or_unit h hdn
  simp [he]

theorem support_of_translated {n : Nat} {A : Nat → Prop}
    (h : TranslatedGreedy n A) :
    costSupport n (owner n (withAnchor n A)) = greedySupport n (withAnchor n A) := by
  have hg := translated_to_greedy h
  have hl := schedule_to_ledger (greedy_to_schedule hg)
  rw [cost_support_eq hl]
  have he : Fresh n (owner n (withAnchor n A)) = withAnchor n A :=
    funext fun d => propext (greedy_iff_fresh hg d).symm
  rw [he]

#print axioms translated_to_greedy
#print axioms greedy_to_translated
#print axioms translated_round_trip
#print axioms cost_support_eq
#print axioms support_of_translated

/-- Exact rational reciprocal cost; no analytic estimates enter this definition. -/
def harmonic (ds : List Nat) : Rat :=
  (ds.map fun (d : Nat) => (1 : Rat) / Rat.ofInt (Int.ofNat d)).sum

noncomputable def ledgerCost (n : Nat) (tau : Nat → Nat) : Rat :=
  harmonic (costSupport n tau)

noncomputable def greedyCost (n : Nat) (S : Nat → Prop) : Rat :=
  harmonic (greedySupport n S)

theorem cost_eq {n : Nat} {tau : Nat → Nat} (h : Ledger n tau) :
    ledgerCost n tau = greedyCost n (Fresh n tau) := by
  unfold ledgerCost greedyCost
  rw [cost_support_eq h]

/-- Integer thresholds suffice for divergence of a nonnegative rational sum. -/
def GreedyDivergence : Prop :=
  ∀ C : Nat, ∃ N : Nat, ∀ n, N ≤ n → ∀ S, Greedy n S →
    Rat.ofInt (Int.ofNat C) ≤ greedyCost n S

def LedgerDivergence : Prop :=
  ∀ C : Nat, ∃ N : Nat, ∀ n, N ≤ n → ∀ tau, Ledger n tau →
    Rat.ofInt (Int.ofNat C) ≤ ledgerCost n tau

/-- The acquisition reformulation preserves the full all-input quantifiers,
not merely the primorial subproblem or an average. -/
theorem divergence_iff : GreedyDivergence ↔ LedgerDivergence := by
  constructor
  · intro h C
    obtain ⟨N,hN⟩ := h C
    refine ⟨N,?_⟩
    intro n hn tau ht
    rw [cost_eq ht]
    exact hN n hn _ (schedule_to_greedy (ledger_to_schedule ht))
  · intro h C
    obtain ⟨N,hN⟩ := h C
    refine ⟨N,?_⟩
    intro n hn S hs
    have hl := schedule_to_ledger (greedy_to_schedule hs)
    have hc := hN n hn _ hl
    rw [cost_eq hl] at hc
    have he : Fresh n (owner n S) = S :=
      funext fun d => propext (greedy_iff_fresh hs d).symm
    rwa [he] at hc

/-- Exact logical negation, with the strict threshold represented by not-le
so it is independent of additional rational-order library lemmas. -/
def BoundedLedgerSubsequence : Prop :=
  ∃ C : Nat, ∀ N : Nat, ∃ n, N ≤ n ∧
    ∃ tau, Ledger n tau ∧ ¬ Rat.ofInt (Int.ofNat C) ≤ ledgerCost n tau

theorem bounded_iff_not_divergence :
    BoundedLedgerSubsequence ↔ ¬ LedgerDivergence := by
  classical
  constructor
  · rintro ⟨C,hC⟩ hd
    obtain ⟨N,hN⟩ := hd C
    obtain ⟨n,hn,tau,ht,hbad⟩ := hC N
    exact hbad (hN n hn tau ht)
  · intro h
    by_cases he : BoundedLedgerSubsequence
    · exact he
    · exfalso
      apply h
      intro C
      by_cases hex : ∃ N : Nat, ∀ n, N ≤ n → ∀ tau, Ledger n tau →
          Rat.ofInt (Int.ofNat C) ≤ ledgerCost n tau
      · exact hex
      · exact False.elim (he ⟨C,fun N => by
          by_cases hbad : ∃ n, N ≤ n ∧
              ∃ tau, Ledger n tau ∧ ¬ Rat.ofInt (Int.ofNat C) ≤ ledgerCost n tau
          · exact hbad
          · exact False.elim (hex ⟨N,fun n hn tau ht => by
              by_cases hc : Rat.ofInt (Int.ofNat C) ≤ ledgerCost n tau
              · exact hc
              · exact False.elim (hbad ⟨n,hn,tau,ht,hc⟩)⟩)⟩)

#print axioms cost_eq
#print axioms divergence_iff
#print axioms bounded_iff_not_divergence

theorem anchor_round_trip {n : Nat} {S : Nat → Prop} (h : Greedy n S) :
    withAnchor n (translated n S) = S := by
  funext d
  apply propext
  constructor
  · rintro ⟨hd,h0 | ht⟩
    · subst d
      exact greedy_zero h hd
    · have he : n-(n-d)=d := by omega
      have hs := ht.2.2
      rwa [he] at hs
  · intro hs
    have hd := ((h d).mp hs).1
    refine ⟨hd,?_⟩
    by_cases h0 : d = 0
    · exact Or.inl h0
    · exact Or.inr ⟨by omega,by omega,by
        rw [show n-(n-d)=d by omega]
        exact hs⟩

/-- Rational target in the repository's translated-coordinate convention.
The support still excludes zero and the offset n. -/
def TranslatedDivergence : Prop :=
  ∀ C : Nat, ∃ N : Nat, ∀ n, N ≤ n → ∀ A, TranslatedGreedy n A →
    Rat.ofInt (Int.ofNat C) ≤ greedyCost n (withAnchor n A)

theorem translated_divergence_iff : TranslatedDivergence ↔ LedgerDivergence := by
  rw [← divergence_iff]
  constructor
  · intro h C
    obtain ⟨N,hN⟩ := h C
    refine ⟨N,?_⟩
    intro n hn S hs
    have hc := hN n hn _ (greedy_to_translated hs)
    rwa [anchor_round_trip hs] at hc
  · intro h C
    obtain ⟨N,hN⟩ := h C
    exact ⟨N,fun n hn A ha => hN n hn _ (translated_to_greedy ha)⟩

theorem prime_above_anchor {n p : Nat} {tau : Nat → Nat} (h : Ledger n tau)
    (hp : Prime p) (hn : n < p) : tau p = n := by
  have hb := h.bounded p
  by_cases ht : tau p < n
  · have hd := h.incidence p hp ht
    have hl := Nat.le_of_dvd (by omega : 0 < n-tau p) hd
    omega
  · omega

#eval harmonic [1,3]

#print axioms anchor_round_trip
#print axioms translated_divergence_iff
#print axioms prime_above_anchor

end Erdos460.Acquisition
