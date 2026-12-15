import ForkedOdd
import Dense
namespace Pebbling
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {r x a : V} {C : Config V} {p : ℕ}

theorem triple_cap (base : ∀ D : Config V, p ≤ ∑ z,D z → Solvable G D r)
    (fail : ¬ Produces G C (pile r 2)) (size : p+7 ≤ ∑ z,C z)
    (cx : 0 < C x) (w : LastTwo G r x a)
    (S : Finset V) (reach : ∀ i ∈ S, G.Adj i x) :
    (∑ i ∈ S,C i/2) ≤ 2 := by
  by_contra! high
  let A (i : V) := if i ∈ S then C i/2 else 0
  have supply : 3 ≤ ∑ i,A i := by simpa [A,← sum_filter] using (show 3 ≤ ∑ i ∈ S,C i/2 by omega)
  obtain ⟨Q,sub,count⟩ := subconfig_of_size A 3 supply
  let B := ∑ i,pile i (2*Q i)
  have point (z : V) : B z = 2*Q z := by simp [B,pile]
  have small : B ≤ C := by
    intro z
    have h : Q z ≤ A z := sub z
    change B z ≤ C z
    rw [point]
    unfold A at h
    split at h <;> omega
  have absent : x ∉ S := fun h => (reach x h).ne rfl
  have empty : B x = 0 := by
    have h : Q x ≤ A x := sub x
    simp [A,absent] at h
    simp [point,h]
  have win : Produces G B (∑ i,pile x (Q i)) := by
    apply Produces.sum
    intro i _
    by_cases hi : i ∈ S
    · exact Produces.pairs (reach i hi) _
    have h : Q i ≤ A i := sub i
    simp [A,hi] at h
    apply Produces.of_le
    intro z
    simp [pile,h]
  have eq : (∑ i,pile x (Q i)) = pile x 3 := by
    ext z
    by_cases e : z = x <;> simp [pile,e,count]
  rw [eq] at win
  have step := win.add (Produces.of_le (le_refl (pile x 1)))
  rw [RootTree.join_pile] at step
  apply short_payment base fail _ (add_spare small empty cx)
    (step.trans ((Produces.pairs w.1 2).trans (Produces.move w.2.1)))
  simpa [Pi.add_apply,sum_add_distrib,point,← mul_sum,count,pile] using size

end Pebbling
#print axioms Pebbling.triple_cap
