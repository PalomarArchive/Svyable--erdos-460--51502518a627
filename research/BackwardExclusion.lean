module
public import Finite

@[expose] public section
namespace Erdos460.BackwardExclusion
open Erdos460

/-! Clean-room finite lemmas, in the anchored strict-prefix convention.
The base Finite.Greedy predicate uses translates, not offsets.
These lemmas do not assert pointwise divergence. -/

/-- A rejection witness at translate x, with its strictly earlier owner y.
The anchor n is an owner, but is not a member of A. -/
def EarlierOwner (n : ℕ) (A : Finset ℕ) (x y q : ℕ) : Prop :=
  x < y ∧ y ≤ n ∧ (y = n ∨ y ∈ A) ∧ q.Prime ∧ q ∣ x ∧ q ∣ y

theorem earlier_owner {n x : ℕ} {A : Finset ℕ}
    (hG : Greedy true n A) (hx : x ∈ Finset.Ico 1 n) (hxA : x ∉ A) :
    ∃ y q : ℕ, EarlierOwner n A x y q := by
  classical
  by_cases hz : Nat.Coprime x n
  · have he : ∃ y : ℕ, y ∈ A ∧ x < y ∧ ¬ Nat.Coprime x y := by
      by_contra h
      apply hxA
      apply hG.2.2 x hx (fun _ ↦ hz)
      intro y hy hxy
      by_contra hc
      exact h ⟨y, hy, hxy, hc⟩
    obtain ⟨y, hy, hxy, hc⟩ := he
    obtain ⟨q, hq, hqx, hqy⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    exact ⟨y, q, hxy, (Finset.mem_Ico.mp (hG.1.1 hy)).2.le,
      Or.inr hy, hq, hqx, hqy⟩
  · obtain ⟨q, hq, hqx, hqn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hz
    exact ⟨n, q, (Finset.mem_Ico.mp hx).2, le_rfl, Or.inl rfl,
      hq, hqx, hqn⟩

/-- Backward exclusion: a conflicting earlier candidate must have been
blocked by a prime absent from the eventual selected translate m.
The same prime cannot divide the displacement x-m. -/
theorem backward_exclusion {n m x : ℕ} {A : Finset ℕ}
    (hG : Greedy true n A) (hm : m ∈ A) (hmx : m < x) (hxn : x ≤ n)
    (hconf : ¬ Nat.Coprime m x) :
    ∃ y q : ℕ, EarlierOwner n A x y q ∧ ¬ q ∣ m ∧
      ¬ q ∣ x-m ∧ q ≤ y-x := by
  have hne : x ≠ n := by
    intro he
    subst x
    exact hconf (hG.2.1 m hm rfl)
  have hi := Finset.mem_Ico.mp (hG.1.1 hm)
  have hx : x ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr (by omega)
  have hxA : x ∉ A := by
    intro h
    exact hconf (hG.1.2 hm h (ne_of_lt hmx))
  obtain ⟨y, q, ho⟩ := earlier_owner hG hx hxA
  have ho' := ho
  rcases ho with ⟨hxy, hyn, hy, hq, hqx, hqy⟩
  have hmc : Nat.Coprime m y := by
    rcases hy with rfl | hyA
    · exact hG.2.1 m hm rfl
    · exact hG.1.2 hm hyA (ne_of_lt (hmx.trans hxy))
  have hqm : ¬ q ∣ m := by
    intro hd
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q, hq, hd, hqy⟩) hmc
  have hgap : ¬ q ∣ x-m := by
    intro hd
    have hh := Nat.dvd_sub hqx hd
    rw [show x-(x-m) = m by omega] at hh
    exact hqm hh
  exact ⟨y, q, ho', hqm, hgap,
    Nat.le_of_dvd (Nat.sub_pos_of_lt hxy) (Nat.dvd_sub hqy hqx)⟩

/-- Arithmetic filter independent of a proposed owner allocation:
an earlier conflicting translate whose small prime factors all divide m
makes selecting m impossible. -/
theorem forbidden_predecessor {n m x : ℕ} {A : Finset ℕ}
    (hG : Greedy true n A) (hmx : m < x) (hxn : x ≤ n)
    (hconf : ¬ Nat.Coprime m x)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ x → q ≤ n-x → q ∣ m) :
    m ∉ A := by
  intro hm
  obtain ⟨y, q, ho, hqm, _, hqgap⟩ :=
    backward_exclusion hG hm hmx hxn hconf
  rcases ho with ⟨_, hyn, _, hq, hqx, _⟩
  exact hqm (hsmall q hq hqx (by omega))

/-- If the same prime blocks two predecessors on the p progression,
their indices lie in the same nonzero residue class modulo q.
This is spacing, not injection. -/
theorem same_witness_spacing {m p q k l : ℕ}
    (hp : p ∣ m) (hq : q.Prime) (hnm : ¬ q ∣ m)
    (hk : q ∣ m+k*p) (hl : q ∣ m+l*p) (hkl : k < l) :
    q ≠ p ∧ ¬ q ∣ k ∧ ¬ q ∣ l ∧ q ∣ l-k := by
  have hnp : ¬ q ∣ p := fun h ↦ hnm (dvd_trans h hp)
  have hn : ∀ i : ℕ, q ∣ m+i*p → ¬ q ∣ i := by
    intro i hi hid
    have hh := Nat.dvd_sub hi (dvd_mul_of_dvd_left hid p)
    rw [show (m+i*p)-i*p = m by omega] at hh
    exact hnm hh
  have hd := Nat.dvd_sub hl hk
  have he : (m+l*p)-(m+k*p) = (l-k)*p := by
    rw [Nat.sub_mul] <;> omega
  rw [he] at hd
  refine ⟨?_, hn k hk, hn l hl, (hq.dvd_mul.mp hd).resolve_right hnp⟩
  intro heq
  exact hnp (heq ▸ dvd_rfl)

/-- Each prime multiplier p with p*m ≤ n must be owned at a translate
strictly above p*m, whenever m>1 is selected. -/
theorem prime_multiplier_deadline {n m p : ℕ} {A : Finset ℕ}
    (hG : Greedy true n A) (hm : m ∈ A) (hm1 : 1 < m)
    (hp : p.Prime) (hpn : p*m ≤ n) :
    ∃ y : ℕ, p*m < y ∧ y ≤ n ∧ (y = n ∨ y ∈ A) ∧ p ∣ y := by
  have hmle := Nat.mul_le_mul_right m hp.two_le
  have hmx : m < p*m := by omega
  have hconf : ¬ Nat.Coprime m (p*m) := by
    have hmin : m.minFac.Prime := Nat.minFac_prime (by omega)
    have hd := Nat.minFac_dvd m
    exact Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨m.minFac, hmin, hd, dvd_mul_of_dvd_right hd p⟩
  obtain ⟨y, q, ho, hqm, _, _⟩ :=
    backward_exclusion hG hm hmx hpn hconf
  rcases ho with ⟨hxy, hyn, hy, hq, hqx, hqy⟩
  have hqp : q ∣ p := (hq.dvd_mul.mp hqx).resolve_right hqm
  have heq : q = p := by
    rcases (Nat.dvd_prime hp).mp hqp with h | h
    · have := hq.two_le
      omega
    · exact h
  exact ⟨y, hxy, hyn, hy, heq ▸ hqy⟩

/-- Boundary: even the anchor cannot be a conflicting predecessor. -/
theorem anchor_boundary {n m : ℕ} {A : Finset ℕ}
    (hG : Greedy true n A) (hm : m ∈ A) : Nat.Coprime m n :=
  hG.2.1 m hm rfl

def sample : Finset ℕ := {1,7,9,11,13,17,19}

/-- Exact n=20 certificate, not a feasible but nongreedy assignment. -/
theorem sample_greedy : Greedy true 20 sample := by
  classical
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro x hx
    simp only [sample, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro x hx y hy hxy
    change x ∈ sample at hx
    change y ∈ sample at hy
    simp only [sample, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact (hxy rfl).elim | decide
  · intro x hx _
    simp only [sample, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro x hx hz he
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hx
    interval_cases x <;>
      first
      | decide
      | exfalso
        have hc := hz rfl
        revert hc
        decide
      | exfalso
        have hc := he 9 (by decide) (by decide)
        revert hc
        decide

/-- Positive and falsifier: the anchor's prime 2 blocks both translates
12 and 18 before the selected translate 9 claims prime 3. -/
theorem sample_repeated_witness :
    Greedy true 20 sample ∧ 9 ∈ sample ∧
    EarlierOwner 20 sample 12 20 2 ∧ EarlierOwner 20 sample 18 20 2 :=
  ⟨sample_greedy, by decide, by unfold EarlierOwner; decide,
    by unfold EarlierOwner; decide⟩

#print axioms earlier_owner
#print axioms backward_exclusion
#print axioms forbidden_predecessor
#print axioms same_witness_spacing
#print axioms prime_multiplier_deadline
#print axioms anchor_boundary
#print axioms sample_greedy
#print axioms sample_repeated_witness

end Erdos460.BackwardExclusion
