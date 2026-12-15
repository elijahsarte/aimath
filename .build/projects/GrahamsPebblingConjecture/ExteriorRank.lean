import ExteriorChain
namespace Pebbling
open Finset SimpleGraph
universe u

def ExitRank {I : Type u} (H : SimpleGraph I) (t : I) (k : ℕ) (h : I → ℕ) :=
  h t = 0 ∧ (∀ i, h i ≤ k) ∧ ∀ i, i ≠ t → ¬ H.Adj i t →
    (h i = 0 → ∃ a b, h a = 0 ∧ h b = 0 ∧ a ≠ b ∧
      H.Adj t a ∧ H.Adj t b ∧ H.Adj a i ∧ H.Adj b i) ∧
    (0 < h i → ∃ a j, h a = h i ∧ h j < h i ∧ H.Adj i a ∧ H.Adj a t ∧ H.Adj i j)

variable {I : Type u} [Fintype I] [DecidableEq I] {H : SimpleGraph I} {t : I}
  {k : ℕ} {h : I → ℕ}

theorem ExitRank.chain (rank : ExitRank H t k h) : ExteriorChain k H t := by
  induction k generalizing I with
  | zero =>
    rw [ExteriorChain]
    intro i ne far
    obtain ⟨a,b,_,_,z⟩ := (rank.2.2 i ne far).1 (Nat.eq_zero_of_le_zero (rank.2.1 i))
    exact ⟨a,b,z⟩
  | succ k ih =>
    rw [ExteriorChain]
    let S := univ.filter (fun i => h i ≤ k)
    have low (i : I) : i ∈ S ↔ h i ≤ k := by simp [S]
    have ht : t ∈ S := (low t).mpr (by rw [rank.1]; omega)
    have top (i) (hi : i ∉ S) : h i = k+1 := by
      have := rank.2.1 i
      rw [low] at hi
      omega
    refine ⟨S,ht,?_,?_,ih (h := fun i : S => h i.val) ?_⟩
    · intro i hi far
      have out := mem_compl.mp hi
      have eq := top i out
      obtain ⟨a,_,ha,_,e,f,_⟩ := (rank.2.2 i (fun z => out (z.symm ▸ ht)) far).2 (by omega)
      exact ⟨a,mem_compl.mpr (by rw [low]; omega),e,f⟩
    · intro i out
      by_cases near : H.Adj i t
      · exact ⟨t,ht,near⟩
      have eq := top i out
      obtain ⟨_,j,_,hj,_,_,e⟩ := (rank.2.2 i (fun z => out (z.symm ▸ ht)) near).2 (by omega)
      exact ⟨j,(low j).mpr (by omega),e⟩
    refine ⟨rank.1,fun i => (low i).mp i.property,?_⟩
    intro i ne far
    have row := rank.2.2 i (fun eq => ne (Subtype.ext eq)) far
    have small := (low i).mp i.property
    constructor
    · intro zero
      obtain ⟨a,b,ha,hb,d,x,y,v,w⟩ := row.1 zero
      exact ⟨⟨a,(low a).mpr (by omega)⟩,⟨b,(low b).mpr (by omega)⟩,ha,hb,
        fun e => d (congrArg Subtype.val e),x,y,v,w⟩
    intro pos
    obtain ⟨a,j,ha,hj,e,f,g⟩ := row.2 pos
    exact ⟨⟨a,(low a).mpr (by omega)⟩,⟨j,(low j).mpr (by omega)⟩,ha,hj,e,f,g⟩

end Pebbling
#print axioms Pebbling.ExitRank.chain
