import FourConnected
namespace Pebbling
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {r : V} {A : Config V}

theorem Assembly.pair_inside (tree : Assembly G r A) :
    A = pile r 1 ∨ ∃ i, 2 ≤ A i := by
  induction tree with
  | leaf => exact Or.inl rfl
  | @join u v B D e _ _ left right =>
    right
    rcases left with l|⟨i,hi⟩
    · rcases right with h|⟨j,hj⟩
      · exact ⟨u,by simp [l,h,pile]⟩
      exact ⟨j,by simp only [Pi.add_apply]; omega⟩
    exact ⟨i,by simp only [Pi.add_apply]; omega⟩

variable [Fintype V]

theorem Assembly.gate_prune (tree : Assembly G r A) (X : Finset V)
    (reach : ∀ i, 2 ≤ A i → ∀ u ∈ X, G.Adj i u) :
    ∃ B : Config V, B ≤ A ∧ Solvable G B r ∧
      (∑ z ∈ X,B z) ≤ pairMass A + (if r ∈ X ∧ 0 < A r then 1 else 0) := by
  induction tree with
  | leaf v =>
    refine ⟨_,le_refl _,Produces.of_le (le_refl _),?_⟩
    simp [pile]
  | @join u v C D e l h left right =>
    by_cases gate : u ∈ X ∧ 0 < (C+D) u
    · have ex : ∃ i, 2 ≤ (C+D) i := by
        rcases l.pair_inside with a|⟨i,hi⟩
        · rcases h.pair_inside with b|⟨j,hj⟩
          · exact ⟨u,by simp [a,b,pile]⟩
          exact ⟨j,by simp only [Pi.add_apply]; omega⟩
        exact ⟨i,by simp only [Pi.add_apply]; omega⟩
      obtain ⟨i,hi⟩ := ex
      have edge := reach i hi u gate.1
      have off : i ∉ X := fun m => (reach i hi i m).ne rfl
      refine ⟨pile i 2 + pile u 1,?_,relay edge e,?_⟩
      · apply add_spare _ (by simp [pile,edge.ne.symm]) gate.2
        intro z
        simp only [Pi.add_apply] at hi
        by_cases a : z = i <;> simp [pile,a,hi]
      have bound : (C+D) i/2 ≤ pairMass (C+D) :=
        single_le_sum (f := fun z => (C+D) z/2) (fun _ _ => Nat.zero_le _) (mem_univ i)
      simp only [Pi.add_apply] at hi bound
      simp [sum_add_distrib,pile,gate.1,off]
      omega
    obtain ⟨L,lc,win,low⟩ := left (fun i hi => reach i (by simp only [Pi.add_apply]; omega))
    obtain ⟨M,md,hit,small⟩ := right (fun i hi => reach i (by simp only [Pi.add_apply]; omega))
    have pair := win.add hit
    rw [RootTree.join_pile] at pair
    refine ⟨L+M,fun z => Nat.add_le_add (lc z) (md z),pair.trans (Produces.move e),?_⟩
    have both : pairMass C + pairMass D ≤ pairMass (C+D) := by
      unfold pairMass
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro z _
      simp only [Pi.add_apply]
      omega
    simp only [Pi.add_apply,sum_add_distrib] at gate ⊢
    have lzero : ¬ (u ∈ X ∧ 0 < C u) := fun a => gate ⟨a.1,by have := a.2; omega⟩
    have rzero : ¬ (u ∈ X ∧ 0 < D u) := fun a => gate ⟨a.1,by have := a.2; omega⟩
    simp only [lzero,rzero,↓reduceIte,add_zero] at low small
    omega

end Pebbling
#print axioms Pebbling.Assembly.gate_prune
