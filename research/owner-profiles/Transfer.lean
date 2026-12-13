import Envelope

namespace Erdos460.Acquisition.Profile

def finish (E : Nat → Prop) : List Batch → Nat → Prop
  | [] => E
  | B::bs => finish (Extend E B) bs

noncomputable def fees (K D : Nat) (E : Nat → Prop) : List Batch → Nat
  | [] => 0
  | B::bs => fee K D E B + fees K D (Extend E B) bs

theorem telescope {n D K : Nat} {S} (g : Greedy n S)
    (bs : List Batch) (h : ∀ B ∈ bs, Shield n D S B ∧ ∀ p ∈ B.P++B.Q, p ∣ K)
    (E : Nat → Prop) :
    K * mass K (kept D S (finish E bs)) ≤
    K * mass K (kept D S E) + fees K D E bs := by
  induction bs generalizing E with
  | nil => simp [fees,finish]
  | cons B bs ih =>
    obtain ⟨hs,hk⟩ := h B (by simp)
    have ha := step g hs hk E
    have hb := ih (fun C hC => h C (List.mem_cons_of_mem _ hC)) (Extend E B)
    rw [finish,fees]
    omega

/-- The final endpoint pays all batches at once. Each fee only sees
the factors through its own stage, even on a much longer final scan. -/
theorem prefix_bound {n D K : Nat} {S} (g : Greedy n S)
    (bs : List Batch) (h : ∀ B ∈ bs, Shield n D S B ∧ ∀ p ∈ B.P++B.Q, p ∣ K)
    (E : Nat → Prop)
    (hcov : ∀ p, Prime p → p≤D → ¬ p ∣ n → finish E bs p) :
    K * mass K (rows D S) ≤ K * mass K (kept D S E) + fees K D E bs := by
  have hi : mass K (rows D S) ≤ mass K (kept D S (finish E bs)) := by
    apply mass_le K (rows_nodup D S)
    intro d hd
    obtain ⟨hd0,hdD,hs⟩ := mem_rows.mp hd
    refine mem_rows.mpr ⟨hd0,hdD,hs,?_⟩
    intro p hp hpd
    have := Nat.le_of_dvd hd0 hpd
    apply hcov p hp (by omega)
    intro hpn
    have hn := ((g d).mp hs).1
    exact Nat.not_coprime_of_dvd_of_dvd hp.1 (Nat.dvd_sub hpn hpd)
      (by simpa using hpn : p ∣ n-0)
      (greedy_pairwise g hs (greedy_zero g (by omega)) (by omega))
  exact Nat.le_trans (Nat.mul_le_mul_left K hi) (telescope g bs h E)

/-- A selected owner b below all new primes can simultaneously claim
the whole list and shield the prescribed short cofactor range. -/
theorem install {n D b : Nat} {r S} (g : Greedy n S) (hr : Realizes n D r)
    (hb : S b) (B : Batch)
    (hp : ∀ p ∈ B.P, Prime p ∧ b<p ∧ p≤D ∧ r p=b)
    (hq : ∀ m, 0<m → m≤B.M → ∃ q, Prime q ∧ b<q ∧ q≤D ∧ r q=b ∧
        ∀ p ∈ B.P, q ∣ p*m-b) :
    (∀ p ∈ B.P, owner n S p = b) ∧ Shield n D S B := by
  constructor
  · intro p hpm
    obtain ⟨hpr,hbp,hD,he⟩ := hp p hpm
    have act : Active r p S := by unfold Active; rw [he]; exact ⟨hbp,hb⟩
    exact (first_owner g hr hpr hD act).trans he
  · intro p hpm m hm hM _
    obtain ⟨q,he,hbq,hqD,hrq,hd⟩ := hq m hm hM
    have hbp := (hp p hpm).2.1
    have := Nat.le_mul_of_pos_right p hm
    have := hr.1
    refine ⟨b,q,hb,by omega,he,(mark_iff (by omega)).mpr ?_,hd p hpm⟩
    rw [hr.2 q he hqD,hrq,Nat.mod_eq_of_lt hbq]

/-- On the opposite extension choose prime offsets or twice prime
offsets. The assigned class 1 may not hit another proposed offset. -/
structure Release (r : Nat → Nat) (Z D c : Nat) (ps : List Nat) : Prop where
  base : 2≤Z
  mult : c=1 ∨ c=2
  prime : ∀ p ∈ ps, Prime p ∧ Z<p ∧ c*p≤D
  seed : ∀ p ∈ ps, ∀ q, Prime q → q≤Z → (c*p)%q≠r q
  assign : ∀ q, Prime q → Z<q → q≤D → r q = if q ∈ ps then 1 else 0
  independent : ∀ p ∈ ps, ∀ q ∈ ps, (c*p)%q ≠ 1

theorem avoids_release {r Z D c ps} (rel : Release r Z D c ps)
    {p : Nat} (hpm : p ∈ ps) : Avoids r (c*p) := by
  obtain ⟨hp,_,hd⟩ := rel.prime p hpm
  intro q hq hle
  by_cases hz : q≤Z
  · exact rel.seed p hpm q hq hz
  rw [rel.assign q hq (by omega) (by omega)]
  by_cases hmem : q ∈ ps
  · rw [ite_eq_left hmem]
    exact rel.independent p hpm q hmem
  rw [ite_eq_right hmem]
  intro he
  have hqc : Nat.Coprime q c := by
    have := rel.base
    have := rel.mult
    apply (coprime_iff_no_common_prime (by omega : 0<q)).mpr
    intro t ht htq htc
    have htc' := Nat.le_of_dvd (by omega : 0<c) htc
    have := ht.1
    rcases hq.2 t htq with h|h <;> omega
  have hqp := hqc.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero he)
  have heq := (hp.2 q hqp).resolve_left (by have := hq.1; omega)
  exact hmem (heq.symm ▸ hpm)

theorem scale_nodup {c : Nat} (hc : 0<c) {ps : List Nat} (h : ps.Nodup) :
    (ps.map (c * ·)).Nodup := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp h
    rw [List.map_cons]
    refine List.nodup_cons.mpr ⟨?_,ih ht⟩
    intro hm
    obtain ⟨t,hmt,he⟩ := List.mem_map.mp hm
    have := Nat.eq_of_mul_eq_mul_left hc he
    exact hn (this ▸ hmt)

theorem release_bound {n D Z c : Nat} {S r ps} (g : Greedy n S)
    (hr : Realizes n D r) (rel : Release r Z D c ps) (hn : ps.Nodup) (K : Nat) :
    mass K (ps.map (c * ·)) ≤ mass K (rows D S) := by
  have := rel.mult
  apply mass_le K (scale_nodup (by omega : 0<c) hn)
  intro a ha
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
  obtain ⟨_,hz,hd⟩ := rel.prime p hp
  exact mem_rows.mpr ⟨Nat.mul_pos (by omega) (by omega),hd,
    forced g hr hd (avoids_release rel hp)⟩

#print axioms telescope
#print axioms prefix_bound
#print axioms install
#print axioms avoids_release
#print axioms scale_nodup
#print axioms release_bound
end Erdos460.Acquisition.Profile
