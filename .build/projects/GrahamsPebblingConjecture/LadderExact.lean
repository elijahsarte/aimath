import LadderStep
import ChainExact
namespace Pebbling.Ladder

theorem depth_bound {k m : ℕ} {h : Vertex k → ℕ}
    (cert : ExitRank (graph k) none m h) : k ≤ m := by
  have descend (a : ℕ) (le : a ≤ k) :
      let i : Fin (k+1) := ⟨a,by omega⟩
      h (far i)+a ≤ m ∧ ∀ j : Fin (k+1), j.val+1 = a →
        h (far i) < h (far j) ∧ h (far j) = h (gate j) := by
    induction a with
    | zero =>
      refine ⟨cert.2.1 _,?_⟩
      intro j eq
      omega
    | succ a ih =>
      obtain ⟨size,before⟩ := ih (by omega)
      have step := force_step cert ⟨a,by omega⟩ le before
      dsimp only at size step ⊢
      refine ⟨by omega,?_⟩
      intro j eq
      have same : j = ⟨a,by omega⟩ := Fin.ext (by simp; omega)
      rw [same]
      exact step
  exact (Nat.le_add_left _ _).trans (descend k le_rfl).1

theorem exact_depth (k : ℕ) :
    ExteriorChain k (graph k) none ∧ ∀ m, ExteriorChain m (graph k) none → k ≤ m := by
  refine ⟨(ranks k).chain,?_⟩
  intro m chain
  obtain ⟨_,cert⟩ := chain.rank
  exact depth_bound cert

theorem sufficient (k : ℕ) (C : Config (Vertex k)) (big : 2*k+4 ≤ ∑ z,C z) :
    Solvable (graph k) C none := by
  apply (ranks k).chain.base
  apply le_trans _ big
  simp only [Vertex,Fintype.card_option,Fintype.card_sum,Fintype.card_fin]
  omega

end Pebbling.Ladder
#print axioms Pebbling.Ladder.depth_bound
#print axioms Pebbling.Ladder.exact_depth
#print axioms Pebbling.Ladder.sufficient
