import ExteriorBase

namespace Pebbling
open Finset SimpleGraph
universe u
def ExteriorChain : ℕ → {I : Type u} → [Fintype I] → [DecidableEq I] →
    SimpleGraph I → I → Prop
  | 0, _, _, _, H, t => TwoWays H t
  | k+1, I, _, _, H, t =>
    ∃ (S : Finset I) (ht : t ∈ S),
      (∀ i ∈ Sᶜ, ¬ H.Adj i t → ∃ w ∈ Sᶜ, H.Adj i w ∧ H.Adj w t) ∧
      (∀ i ∉ S, ∃ j ∈ S, H.Adj i j) ∧ ExteriorChain k (H.induce (S : Set I)) ⟨t,ht⟩

variable {I : Type u} [Fintype I] [DecidableEq I] {H : SimpleGraph I} {t : I}
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {r : V} {p k : ℕ}

theorem ExteriorChain.one : ExteriorChain 1 H t ↔ ExteriorTest H t (forcedExits H t) := by
  rw [exterior_iff]
  rfl

theorem ExteriorChain.product
    (base : ∀ D : Config V, p ≤ ∑ z,D z → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (chain : ExteriorChain k H t)
    (C : Config (V × I)) (size : Fintype.card I*p ≤ ∑ z,C z) :
    Solvable (G □ H) C (r,t) := by
  induction k generalizing I with
  | zero => exact two_ways_product base two chain C size
  | succ k ih =>
    rw [ExteriorChain] at chain
    obtain ⟨S,ht,via,reach,core⟩ := chain
    apply exterior_transfer base two S ht via reach (q := S.card*p) _ C
    · rw [← Nat.add_mul,add_comm S.card,card_compl_add_card]
      exact size
    intro D big
    exact ih core D (by simpa using big)

theorem ExteriorChain.radius (chain : ExteriorChain k H t)
    (i : I) (ne : i ≠ t) (far : ¬ H.Adj i t) :
    ∃ w, H.Adj i w ∧ H.Adj w t := by
  induction k generalizing I with
  | zero =>
    rw [ExteriorChain] at chain
    obtain ⟨a,_,_,x,_,y,_⟩ := chain i ne far
    exact ⟨a,y.symm,x.symm⟩
  | succ k ih =>
    rw [ExteriorChain] at chain
    obtain ⟨S,ht,via,_,core⟩ := chain
    by_cases hi : i ∈ S
    · obtain ⟨w,e,f⟩ := ih core ⟨i,hi⟩ (fun eq => ne (congrArg Subtype.val eq)) far
      exact ⟨w,e,f⟩
    obtain ⟨w,_,e,f⟩ := via i (mem_compl.mpr hi) far
    exact ⟨w,e,f⟩

end Pebbling
#print axioms Pebbling.ExteriorChain.one
#print axioms Pebbling.ExteriorChain.product
#print axioms Pebbling.ExteriorChain.radius
