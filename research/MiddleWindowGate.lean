import Init

/-! Finite arithmetic gate for the second escape window.
No claim about the full harmonic sum or asymptotic sieve estimates. -/
namespace Erdos460MiddleWindow

/-- In the even-anchor regime a common odd divisor of two odd-offset
marks has even positive quotient in their offset difference. -/
theorem odd_gap_even_quotient {a b r k : Nat}
    (hab : b < a) (ha : a % 2 = 1) (hb : b % 2 = 1)
    (hr : r % 2 = 1) (hgap : a-b = r*k) :
    2 ≤ k ∧ k % 2 = 0 := by
  have hm : (a-b) % 2 = 0 := by omega
  rw [hgap, Nat.mul_mod, hr] at hm
  have hk : k % 2 = 0 := by simpa using hm
  have hn : k ≠ 0 := by
    intro h
    simp [h] at hgap
    omega
  omega

/-- Any actual shared-prime witness below 3q has owner offset 1 and
gap 2r, assuming the first survivor and parity facts. -/
theorem second_window_witness {q a b r : Nat}
    (ha : a < 3*q) (hb : b < a)
    (haodd : a % 2 = 1) (hbodd : b % 2 = 1)
    (hrodd : r % 2 = 1) (hr : q ≤ r)
    (hprior : b < q → b = 1) (hdiv : r ∣ a-b) :
    b = 1 ∧ a = 2*r+1 := by
  obtain ⟨k,hk⟩ := hdiv
  have ⟨hk2,_⟩ := odd_gap_even_quotient hb haodd hbodd hrodd hk
  have hkle : k < 3 := by
    by_cases h : k < 3
    · exact h
    · have h3 : 3 ≤ k := by omega
      have hmul := Nat.mul_le_mul_left r h3
      rw [← hk] at hmul
      omega
  have hke : k = 2 := by omega
  rw [hke, Nat.mul_comm] at hk
  have hbq : b < q := by omega
  have hb1 := hprior hbq
  omega

/-- A prime r that owns offset 1 cannot be the proper-factor witness
of a first-window odd offset strictly between r and 2r.
The divisibility hypotheses refer to the same n. -/
theorem proper_witness_not_one {n a r : Nat}
    (han : a < n) (har : r < a) (ha2 : a < 2*r)
    (haodd : a % 2 = 1) (hrodd : r % 2 = 1)
    (hr : 2 < r) (hda : r ∣ n-a) (hd1 : r ∣ n-1) : False := by
  have hdiff := Nat.dvd_sub hd1 hda
  have heq : n-1-(n-a) = a-1 := by omega
  rw [heq] at hdiff
  obtain ⟨k,hk⟩ := hdiff
  have ⟨hk2,_⟩ := odd_gap_even_quotient (b := 1)
    (by omega) haodd (by decide) hrodd hk
  have hm := Nat.mul_le_mul_left r hk2
  rw [← hk] at hm
  omega

/-- Cardinality accounting for an injective choice of first-window
proper witnesses and a disjoint list of second-window blocking primes. -/
theorem joint_mask_budget {proper blocked available : List Nat}
    (hp : proper.Nodup) (hb : blocked.Nodup)
    (hdisj : ∀ p ∈ proper, p ∉ blocked)
    (hps : proper ⊆ available) (hbs : blocked ⊆ available) :
    proper.length + blocked.length ≤ available.length := by
  have hnd : (proper ++ blocked).Nodup := by
    induction proper with
    | nil => simpa using hb
    | cons a t ih =>
      rw [List.nodup_cons] at hp
      simp only [List.cons_append, List.nodup_cons, List.mem_append, not_or]
      exact ⟨⟨hp.1, hdisj a (by simp)⟩,
        ih hp.2 (fun p hm => hdisj p (by simp [hm]))
          (fun p hm => hps (by simp [hm]))⟩
  have hsub : proper ++ blocked ⊆ available := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact hps h
    · exact hbs h
  have h := hnd.length_le_of_subset hsub
  simpa using h

/-- Every later congruent offset is blocked by this actual owner. -/
theorem owner_progression_hit {n b d r : Nat}
    (hbd : b < d) (hdn : d < n)
    (howner : r ∣ n-b) (hgap : r ∣ d-b) : r ∣ n-d := by
  have h := Nat.dvd_sub howner hgap
  have heq : n-b-(d-b) = n-d := by omega
  rwa [heq] at h

#print axioms owner_progression_hit
#print axioms odd_gap_even_quotient
#print axioms second_window_witness
#print axioms proper_witness_not_one
#print axioms joint_mask_budget

end Erdos460MiddleWindow
