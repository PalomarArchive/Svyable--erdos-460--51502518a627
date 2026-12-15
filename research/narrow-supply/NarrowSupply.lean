import AcquisitionFixedPoint

namespace Erdos460.Acquisition.NarrowSupply

/-- A row has no prime factor below L and is coprime to the anchor.
It need not be selected. -/
def Candidate (n L d : Nat) : Prop :=
  0 < d ∧ d < n ∧ 1 < n-d ∧ Nat.Coprime (n-d) n ∧
  ∀ p, Prime p → p ∣ n-d → L ≤ p

/-- Distinct rows in an interval shorter than L have no common prime
factor if every prime factor is at least L. -/
theorem distinct_prime_of_close {n L d e p : Nat}
    (hd : Candidate n L d) (he : Candidate n L e)
    (hne : d ≠ e) (hde : d ≤ e+L-1) (hed : e ≤ d+L-1)
    (hp : Prime p) (hpd : p ∣ n-d) (hpe : p ∣ n-e) : False := by
  have hL := hd.2.2.2.2 p hp hpd
  have hdn := hd.2.1
  have hen := he.2.1
  by_cases h : d < e
  · have hdiv := Nat.dvd_sub hpd hpe
    rw [show n-d-(n-e)=e-d by omega] at hdiv
    have hh := Nat.le_of_dvd (by omega : 0<e-d) hdiv
    omega
  · have hdiv := Nat.dvd_sub hpe hpd
    rw [show n-e-(n-d)=d-e by omega] at hdiv
    have hh := Nat.le_of_dvd (by omega : 0<d-e) hdiv
    omega

theorem candidate_paid {n L d : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (hd : Candidate n L d) :
    ∃ p, Prime p ∧ p ∣ n-d ∧ L ≤ p ∧ 0 < tau p ∧ tau p ≤ d := by
  obtain ⟨p,hp,hpd,hpaid⟩ := h.coverage d hd.2.1 hd.2.2.1
  have hpos : 0 < tau p := by
    by_cases ht : 0 < tau p
    · exact ht
    · have hz : tau p = 0 := by omega
      have hpn : p ∣ n := (anchor_owner (ledger_to_schedule h) (by have := hd.2.1; omega) hp).mp hz
      exact False.elim (Nat.not_coprime_of_dvd_of_dvd hp.1 hpd hpn hd.2.2.2.1)
  exact ⟨p,hp,hpd,hd.2.2.2.2 p hp hpd,hpos,hpaid⟩

private theorem primes_coprime {p q : Nat} (hp : Prime p) (hq : Prime q)
    (hne : p ≠ q) : Nat.Coprime p q := by
  apply (coprime_iff_no_common_prime (by have := hp.1; omega)).mpr
  intro r hr hrp hrq
  rcases hp.2 r hrp with h | h
  · have := hr.1
    omega
  · rcases hq.2 r hrq with h' | h'
    · have := hr.1
      omega
    · exact hne (h.symm.trans h')

private theorem coprime_prod (p : Nat) (l : List Nat)
    (h : ∀ q ∈ l, Nat.Coprime p q) : Nat.Coprime p l.prod := by
  induction l with
  | nil => simp
  | cons q l ih =>
    rw [List.prod_cons]
    exact Nat.Coprime.mul_right (h q (by simp)) (ih (fun r hr => h r (by simp [hr])))

private theorem prod_dvd (l : List Nat) (m : Nat)
    (hn : l.Nodup) (hp : ∀ p ∈ l, Prime p ∧ p ∣ m) :
    l.prod ∣ m := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have hnd := List.nodup_cons.mp hn
    have hp' := hp p (by simp)
    have htail : ∀ q ∈ l, Prime q ∧ q ∣ m := fun q hq => hp q (by simp [hq])
    have hc := coprime_prod p l (fun q hq =>
      primes_coprime hp'.1 (htail q hq).1 (fun he => hnd.1 (he ▸ hq)))
    rw [List.prod_cons]
    exact hc.mul_dvd_of_dvd_of_dvd hp'.2 (ih hnd.2 htail)

private theorem pow_le_prod (L : Nat) (l : List Nat)
    (h : ∀ p ∈ l, L ≤ p) : L^l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.length_cons,Nat.pow_succ,List.prod_cons,Nat.mul_comm p l.prod]
    exact Nat.mul_le_mul (ih (fun q hq => h q (by simp [hq]))) (h p (by simp))

/-- Exact logarithmic capacity without logarithms: a positive owner
cannot carry K+1 distinct primes of size at least L when L^(K+1)≥n. -/
theorem owner_factor_capacity {n a L K : Nat} (l : List Nat)
    (ha : 0<a ∧ a<n) (hL : 1 ≤ L) (hcap : n ≤ L^(K+1))
    (hn : l.Nodup) (hp : ∀ p ∈ l, Prime p ∧ p ∣ n-a ∧ L ≤ p) :
    l.length ≤ K := by
  have hprod := prod_dvd l (n-a) hn (fun p hp' => ⟨(hp p hp').1,(hp p hp').2.1⟩)
  have hu := Nat.le_of_dvd (by omega : 0<n-a) hprod
  have hl := pow_le_prod L l (fun p hp' => (hp p hp').2.2)
  by_cases hc : l.length ≤ K
  · exact hc
  · have hh := Nat.pow_le_pow_right hL (show K+1 ≤ l.length by omega)
    omega

private theorem map_nodup {l : List Nat} {f : Nat → Nat}
    (hn : l.Nodup) (hi : ∀ d ∈ l, ∀ e ∈ l, f d = f e → d=e) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons d l ih =>
    have h := List.nodup_cons.mp hn
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih h.2 (fun a ha b hb he => hi a (by simp [ha]) b (by simp [hb]) he)⟩
    intro hm
    obtain ⟨e,he,hf⟩ := List.mem_map.mp hm
    have hde := hi e (by simp [he]) d (by simp) hf
    exact h.1 (hde ▸ he)

theorem narrow_fibre_capacity {n L D K a : Nat} {tau payer : Nat → Nat}
    (h : Ledger n tau) (rows : List Nat) (hn : rows.Nodup)
    (hL : 1 ≤ L) (hcap : n ≤ L^(K+1))
    (hclose : ∀ d ∈ rows, D ≤ d ∧ d < D+L)
    (hrows : ∀ d ∈ rows, Candidate n L d)
    (hpay : ∀ d ∈ rows, Prime (payer d) ∧ payer d ∣ n-d ∧
      0 < tau (payer d) ∧ tau (payer d) ≤ d)
    (ha : 0<a ∧ a<n) :
    (rows.filter (fun d => tau (payer d) == a)).length ≤ K := by
  let F := rows.filter (fun d => tau (payer d) == a)
  have hf (d : Nat) (hd : d ∈ F) : d ∈ rows ∧ tau (payer d)=a := by
    have hh := List.mem_filter.mp hd
    exact ⟨hh.1,beq_iff_eq.mp hh.2⟩
  have hnd : F.Nodup := hn.sublist List.filter_sublist
  have hi : ∀ d ∈ F, ∀ e ∈ F, payer d=payer e → d=e := by
    intro d hd e he hp
    by_cases hne : d=e
    · exact hne
    · have hd' := (hf d hd).1
      have he' := (hf e he).1
      have h1 := hclose d hd'
      have h2 := hclose e he'
      exact False.elim (distinct_prime_of_close (hrows d hd') (hrows e he') hne
        (by omega) (by omega) (hpay d hd').1 (hpay d hd').2.1
        (by rw [hp]; exact (hpay e he').2.1))
  have hmap := map_nodup hnd hi
  have hp : ∀ p ∈ F.map payer, Prime p ∧ p ∣ n-a ∧ L≤p := by
    intro p hmem
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hmem
    have hh := hf d hd
    have hpd := hpay d hh.1
    have hv := h.incidence (payer d) hpd.1 (by have := hh.2; omega)
    rw [hh.2] at hv
    exact ⟨hpd.1,hv,(hrows d hh.1).2.2.2.2 _ hpd.1 hpd.2.1⟩
  have hh := owner_factor_capacity (F.map payer) ha hL hcap hmap hp
  simpa [F] using hh

private theorem filter_split_length (rows : List Nat) (f : Nat → Nat) (a : Nat) :
    (rows.filter (fun d => f d == a)).length +
      (rows.filter (fun d => !(f d == a))).length = rows.length := by
  induction rows with
  | nil => rfl
  | cons d rows ih =>
    cases h : (f d == a) <;> simp [h] <;> omega

private theorem count_by_fibre (rows owners : List Nat) (f : Nat → Nat) (K : Nat)
    (hm : ∀ d ∈ rows, f d ∈ owners)
    (hc : ∀ a ∈ owners, (rows.filter (fun d => f d == a)).length ≤ K) :
    rows.length ≤ K*owners.length := by
  induction owners generalizing rows with
  | nil =>
    cases rows with
    | nil => simp
    | cons d rows => exact False.elim (by simpa using hm d (by simp))
  | cons a owners ih =>
    let R := rows.filter (fun d => !(f d == a))
    have hR (d : Nat) (hd : d ∈ R) : d ∈ rows ∧ f d ≠ a := by
      have hh := List.mem_filter.mp hd
      exact ⟨hh.1,by simpa using hh.2⟩
    have hmR : ∀ d ∈ R, f d ∈ owners := by
      intro d hd
      rcases List.mem_cons.mp (hm d (hR d hd).1) with he | ht
      · exact False.elim ((hR d hd).2 he)
      · exact ht
    have hcR : ∀ b ∈ owners, (R.filter (fun d => f d == b)).length ≤ K := by
      intro b hb
      have hsub : (R.filter (fun d => f d == b)).Sublist
          (rows.filter (fun d => f d == b)) :=
        List.Sublist.filter _ List.filter_sublist
      exact Nat.le_trans hsub.length_le (hc b (by simp [hb]))
    have h1 := ih R hmR hcR
    have h2 := hc a (by simp)
    have h3 := filter_split_length rows f a
    change (rows.filter (fun d => f d == a)).length + R.length = rows.length at h3
    rw [List.length_cons,Nat.mul_succ]
    omega

/-- Count actual distinct positive owner events, not acquired primes. -/
noncomputable def ownersBefore (n : Nat) (tau : Nat → Nat) (B : Nat) : List Nat :=
  open Classical in
  (List.range (B+1)).filter fun a => decide (0<a ∧ a<n ∧ ∃ p, Prime p ∧ tau p=a)

/-- Owner-independent supply bound at one actual endpoint. A narrow
interval of L-rough, anchor-coprime marks supplies at least one positive
owner per K rows. No independent distribution hypothesis is used. -/
theorem narrow_supply {n L D B K : Nat} {tau : Nat → Nat}
    (h : Ledger n tau) (rows : List Nat) (hn : rows.Nodup)
    (hL : 1 ≤ L) (hcap : n ≤ L^(K+1))
    (hclose : ∀ d ∈ rows, D ≤ d ∧ d < D+L ∧ d ≤ B)
    (hrows : ∀ d ∈ rows, Candidate n L d) :
    rows.length ≤ K*(ownersBefore n tau B).length := by
  classical
  let payer : Nat → Nat := fun d =>
    if hd : Candidate n L d then Classical.choose (candidate_paid h hd) else 0
  have hpay : ∀ d ∈ rows, Prime (payer d) ∧ payer d ∣ n-d ∧
      0 < tau (payer d) ∧ tau (payer d) ≤ d := by
    intro d hd
    have he := hrows d hd
    have hh := Classical.choose_spec (candidate_paid h he)
    simpa only [payer,dite_eq_left he] using And.intro hh.1
      (And.intro hh.2.1 (And.intro hh.2.2.2.1 hh.2.2.2.2))
  apply count_by_fibre rows (ownersBefore n tau B) (fun d => tau (payer d)) K
  · intro d hd
    have hp := hpay d hd
    have hdn := (hrows d hd).2.1
    have hB := (hclose d hd).2.2
    unfold ownersBefore
    apply List.mem_filter.mpr
    exact ⟨List.mem_range.mpr (by omega),by
      simp [hp.2.2.1,show tau (payer d)<n by omega]
      exact ⟨payer d,hp.1,rfl⟩⟩
  · intro a ha
    have hh := List.mem_filter.mp ha
    have hp : 0<a ∧ a<n ∧ ∃ p, Prime p ∧ tau p=a := of_decide_eq_true hh.2
    exact narrow_fibre_capacity h rows hn hL hcap
      (fun d hd => ⟨(hclose d hd).1,(hclose d hd).2.1⟩) hrows hpay ⟨hp.1,hp.2.1⟩

#print axioms narrow_supply

#print axioms distinct_prime_of_close
#print axioms candidate_paid
#print axioms owner_factor_capacity
#print axioms narrow_fibre_capacity
end Erdos460.Acquisition.NarrowSupply

