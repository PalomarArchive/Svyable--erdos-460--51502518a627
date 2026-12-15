import Delay

namespace MiddleDelay
namespace RootFibre

/-- A positive prime hit below the modulus is the first positive hit. -/
theorem no_prior_hit {n p d a : Nat}
    (hdn : d < n) (hpd : p ∣ n-d) (hdp : d < p)
    (had : a < d) (hpa : p ∣ n-a) : False := by
  have hg : p ∣ (n-a)-(n-d) := Nat.dvd_sub hpa hpd
  have hle := Nat.le_of_dvd (by omega : 0 < (n-a)-(n-d)) hg
  omega

theorem residue_of_hit {n p a : Nat} (han : a ≤ n) (hp : p ∣ n-a) :
    n % p = a % p := by
  calc
    n % p = (a+(n-a)) % p := by rw [Nat.add_sub_of_le han]
    _ = a % p := by rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hp]; simp

theorem selected_unique {n p a b : Nat} {B : Nat → Prop}
    (hS : Scan n B) (hp : Prime p) (ha : B a) (hb : B b)
    (hpa : p ∣ n-a) (hpb : p ∣ n-b) : a = b := by
  by_cases h : a < b
  · exact False.elim (not_coprime hp hpb hpa (selected_coprime hS ha hb h))
  · by_cases h' : b < a
    · exact False.elim (not_coprime hp hpa hpb (selected_coprime hS hb ha h'))
    · omega

/-- If an eligible candidate has no other prime divisor capable of
    blocking its acceptance, the designated prime is owned by its deadline. -/
theorem acquisition_by_candidate {n p b : Nat} {B : Nat → Prop}
    (hS : Scan n B) (_hp : Prime p) (hb0 : 0 < b) (hbn : b < n)
    (hpb : p ∣ n-b) (hel : Nat.Coprime (n-b) n)
    (hsmall : ∀ r, Prime r → r ∣ n-b → r < b → r = p) :
    ∃ a, B a ∧ a ≤ b ∧ p ∣ n-a := by
  classical
  by_cases hb : B b
  · exact ⟨b,hb,Nat.le_refl _,hpb⟩
  · have hex : ∃ a, B a ∧ a < b ∧ ¬ Nat.Coprime (n-b) (n-a) := by
      by_cases h : ∃ a, B a ∧ a < b ∧ ¬ Nat.Coprime (n-b) (n-a)
      · exact h
      · exfalso
        refine hb ((hS.2 b hb0 hbn).mpr ⟨hel,?_⟩)
        intro a ha hab
        by_cases hc : Nat.Coprime (n-b) (n-a)
        · exact hc
        · exact False.elim (h ⟨a,ha,hab,hc⟩)
    obtain ⟨a,ha,hab,hc⟩ := hex
    obtain ⟨r,hr,hrb,hra⟩ := common_prime (by omega) hc
    have hgap := Nat.dvd_sub hra hrb
    have hle := Nat.le_of_dvd (by omega : 0 < (n-a)-(n-b)) hgap
    have ha0 := (hS.1 a ha).1
    have he := hsmall r hr hrb (by omega)
    exact ⟨a,ha,by omega,he ▸ hra⟩

/-- A root-owned blocker can suppress the first hit of arbitrarily many
    different primes; this finite adapter certifies actual later acquisition
    from a candidate, rather than presupposing a relaxed owner schedule. -/
theorem middle_child_of_candidate {n Y q c d p b : Nat} {B : Nat → Prop}
    (hS : Scan n B) (hq : Prime q) (hp : Prime p)
    (hc : B c) (hcq : c < q) (hqc : q ∣ n-c)
    (hcd : c < d) (hqd : q ∣ n-d) (hYd : Y < d)
    (hdp : d < p) (hpd : p ∣ n-d)
    (hdb : d < b) (hbn : b < n) (hmid : b*b < n)
    (hpb : p ∣ n-b) (hel : Nat.Coprime (n-b) n)
    (hsmall : ∀ r, Prime r → r ∣ n-b → r < b → r = p) :
    n % q = c ∧ n % p = d ∧ ¬ B d ∧
      ∃ a, B a ∧ Y < a ∧ d < a ∧ a ≤ b ∧ a*a < n ∧ p ∣ n-a := by
  have hroot := (residue_of_hit (Nat.le_of_lt (hS.1 c hc).2) hqc).trans
    (Nat.mod_eq_of_lt hcq)
  have hres := (residue_of_hit (by omega : d ≤ n) hpd).trans (Nat.mod_eq_of_lt hdp)
  have hrej : ¬ B d := fun hd =>
    not_coprime hq hqd hqc (selected_coprime hS hc hd hcd)
  obtain ⟨a,ha,hab,hpa⟩ := acquisition_by_candidate hS hp (by omega) hbn hpb hel hsmall
  have hda : d < a := by
    by_cases h : a < d
    · exact False.elim (no_prior_hit (by omega : d < n) hpd hdp h hpa)
    · by_cases he : a = d
      · exact False.elim (hrej (he ▸ ha))
      · omega
  have hsq : a*a ≤ b*b := Nat.mul_le_mul hab hab
  exact ⟨hroot,hres,hrej,a,ha,by omega,hda,hab,by omega,hpa⟩

/-- For nonanchor parents of an eligible first hit, the prime decreases
    by more than a factor two and the first-hit residue by more than three.
    Anchor-ineligible first hits are deliberately excluded. -/
theorem eligible_parent_contract {n Y p q d c : Nat} {B : Nat → Prop}
    (hS : Scan n B) (hA : Anchored n Y) (hY : 2 ≤ Y)
    (_hp : Prime p) (hq : Prime q) (hc : B c)
    (hcd : c < d) (hdn : d < n) (hdp : d < p)
    (hel : Nat.Coprime (n-d) n) (hqd : q ∣ n-d) (hqc : q ∣ n-c) :
    2*q < p ∧ 3*(n%q) < d := by
  have hqY := factor_large hA hel hq hqd
  have hq3 : 3 ≤ q := by omega
  have hA' : Anchored n (Y+1-1) := by simpa using hA
  have hco := ((hS.2 c (hS.1 c hc).1 (hS.1 c hc).2).mp hc).1
  have hdo := eligible_odd (q:=Y+1) (by omega) hA' hdn hel
  have hco' := eligible_odd (q:=Y+1) (by omega) hA' (hS.1 c hc).2 hco
  have h2 : 2 ∣ d-c := Nat.dvd_of_mod_eq_zero (by omega)
  have hgap : q ∣ d-c := by
    have he : (n-c)-(n-d)=d-c := by omega
    rw [← he]
    exact Nat.dvd_sub hqc hqd
  have hcop := distinct_prime_coprime hq prime_two (by omega)
  have hmul := hcop.mul_dvd_of_dvd_of_dvd h2 hgap
  have hle := Nat.le_of_dvd (by omega : 0 < d-c) hmul
  have hres := residue_of_hit (by omega : c ≤ n) hqc
  have hrle : n % q ≤ c := by
    rw [hres]
    have h := Nat.mod_add_div c q
    omega
  have hrlt := Nat.mod_lt n (by omega : 0 < q)
  omega

/-- Distinct child primes at one first hit must fit in the actual cofactor. -/
theorem coprime_prod {p : Nat} {P : List Nat}
    (h : ∀ r ∈ P, Nat.Coprime p r) : Nat.Coprime p P.prod := by
  induction P with
  | nil => simp
  | cons a t ih =>
    rw [List.prod_cons]
    exact (h a (by simp)).mul_right (ih (fun r hr => h r (by simp [hr])))

theorem distinct_prod_dvd {P : List Nat} {m : Nat}
    (hn : P.Nodup) (hp : ∀ p ∈ P, Prime p)
    (hd : ∀ p ∈ P, p ∣ m) : P.prod ∣ m := by
  induction P with
  | nil => simp
  | cons a t ih =>
    obtain ⟨hnot,ht⟩ := List.nodup_cons.mp hn
    have hpa := hp a (by simp)
    have hc : Nat.Coprime a t.prod := by
      apply coprime_prod
      intro r hr
      have hpr := hp r (by simp [hr])
      have hne : r ≠ a := fun he => hnot (he ▸ hr)
      exact (distinct_prime_coprime hpa hpr hne).symm
    have hdt := ih ht (fun p hp' => hp p (by simp [hp']))
      (fun p hp' => hd p (by simp [hp']))
    rw [List.prod_cons]
    exact hc.mul_dvd_of_dvd_of_dvd (hd a (by simp)) hdt

theorem prod_lower {P : List Nat} {s : Nat} (h : ∀ p ∈ P, s ≤ p) :
    s^P.length ≤ P.prod := by
  induction P with
  | nil => simp
  | cons p t ih =>
    rw [List.length_cons,Nat.pow_succ,List.prod_cons,Nat.mul_comm (s^t.length) s]
    exact Nat.mul_le_mul (h p (by simp)) (ih (fun r hr => h r (by simp [hr])))

/-- The actual blocker consumes a factor of the common mark, leaving only
    its cofactor for all distinct first-hit children. This is an exact
    local height constraint, not a uniform weighted root-fibre bound. -/
theorem common_hit_cofactor {n d q s : Nat} {P : List Nat}
    (hdn : d < n) (hq : Prime q) (hqd : q ∣ n-d)
    (hn : P.Nodup) (hp : ∀ p ∈ P, Prime p)
    (hne : ∀ p ∈ P, p ≠ q) (hd : ∀ p ∈ P, p ∣ n-d)
    (hsize : ∀ p ∈ P, s ≤ p) :
    q * s^P.length ≤ n-d := by
  have hc : Nat.Coprime q P.prod := by
    apply coprime_prod
    intro p hpm
    exact (distinct_prime_coprime hq (hp p hpm) (hne p hpm)).symm
  have hprod := distinct_prod_dvd hn hp hd
  have hdiv := hc.mul_dvd_of_dvd_of_dvd hqd hprod
  have hle := Nat.le_of_dvd (by omega : 0 < n-d) hdiv
  exact Nat.le_trans (Nat.mul_le_mul_left q (prod_lower hsize)) hle

#print axioms no_prior_hit
#print axioms acquisition_by_candidate
#print axioms middle_child_of_candidate
#print axioms eligible_parent_contract
#print axioms common_hit_cofactor
end RootFibre
end MiddleDelay
