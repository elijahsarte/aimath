import OddStock

namespace Pebbling.OddStock
open Finset SimpleGraph
variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V}

def score (m : I → ℕ) := ∑ i, quota (m i)
def holes (m : I → ℕ) := ∑ i, miss (m i)

omit [DecidableEq I] in
theorem donor_exists (m : I → ℕ) (big : 2*Fintype.card I < score m) :
    ∃ i, 3 ≤ quota (m i) := by
  by_contra! h
  have le := sum_le_sum (s := univ) (f := fun i => quota (m i)) (g := fun _ => 2)
    (fun i _ => Nat.le_of_lt_succ (h i))
  simp at le
  rw [Nat.mul_comm] at big
  exact (not_lt_of_ge le) big

theorem double_upgrade (f : Row.Frame G r) (C : Config (V × I)) {i j k : I}
    (a : H.Adj i j) (b : H.Adj i k) (ne : j ≠ k)
    (tall : 3 ≤ quota (amount C i))
    (full : miss (amount C j) = 0) (other : miss (amount C k) = 0) :
    ∃ D, Produces (G □ H) C D ∧ score (amount D) = score (amount C)+1 ∧
      holes (amount D) ≤ holes (amount C)+2 := by
  have large := (stock_bound _).2.2 tall
  obtain ⟨A,one,h⟩ := send f C a (by omega) full
  have hi := h i
  simp [pile,a.ne] at hi
  obtain ⟨D,two,g⟩ := send f A b (by omega) (by have hk := h k; simp [pile,b.ne.symm,ne.symm] at hk; rwa [hk])
  have point (z) :
      quota (amount D z) + pile i 1 z = quota (amount C z) + pile j 1 z + pile k 1 z ∧
      miss (amount D z) ≤ miss (amount C z) + pile j 1 z + pile k 1 z := by
    have hz := h z
    have gz := g z
    by_cases zi : z = i
    · subst z
      simp [pile,a.ne,b.ne] at gz ⊢
      unfold miss quota
      split_ifs <;> omega
    by_cases zj : z = j
    · subst z
      simp [pile,zi,ne] at hz gz ⊢
      unfold miss quota at full ⊢
      split_ifs at * <;> omega
    by_cases zk : z = k
    · subst z
      simp [pile,zi,zj] at hz gz ⊢
      unfold miss quota at other ⊢
      split_ifs at * <;> omega
    simp [pile,zi,zj,zk] at hz gz ⊢
    simp [gz,hz]
  have u := sum_congr (s₁ := univ) rfl fun z _ => (point z).1
  have v := sum_le_sum (s := univ) fun z _ => (point z).2
  simp [sum_add_distrib,pile] at u v
  refine ⟨D,one.trans two,?_,?_⟩ <;> simp only [score,holes] <;> omega

theorem single_upgrade (f : Row.Frame G r) (C : Config (V × I)) {i j : I}
    (edge : H.Adj i j) (tall : 3 ≤ quota (amount C i))
    (full : miss (amount C i) = 1) (other : miss (amount C j) = 0) :
    ∃ D, Produces (G □ H) C D ∧ score (amount D) = score (amount C)+1 := by
  have large := (stock_bound _).2.2 tall
  obtain ⟨D,one,h⟩ := send f C edge (by omega) other
  have point (z) : quota (amount D z) = quota (amount C z) + pile j 1 z := by
    have hz := h z
    by_cases zi : z = i
    · subst z
      simp [pile,edge.ne] at hz ⊢
      unfold miss at full
      unfold quota at full ⊢
      split_ifs at * <;> omega
    by_cases zj : z = j
    · subst z
      simp [pile,zi] at hz ⊢
      unfold miss at other
      unfold quota at other ⊢
      split_ifs at * <;> omega
    simp [pile,zi,zj] at hz ⊢
    rw [hz]
  refine ⟨D,one,?_⟩
  simp [score,point,sum_add_distrib,pile]

end Pebbling.OddStock
#print axioms Pebbling.OddStock.double_upgrade
#print axioms Pebbling.OddStock.single_upgrade
