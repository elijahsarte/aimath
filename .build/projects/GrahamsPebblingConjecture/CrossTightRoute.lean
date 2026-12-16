import CrossLast
namespace Pebbling
open Finset SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : Config V} {t z : V}

theorem CrossFamily.tight_route (h : CrossFamily G) (large : 12 ≤ Fintype.card V)
    (t : V) (D : Config V) :
    ∃ k, Produces G D (pile t k) ∧
      (∑ x,D x) ≤ max (Fintype.card V-1+4*k) (7+8*k) ∧
      (k ≤ 1 → (∑ x,D x) ≤ Fintype.card V-1+k+(∑ x,D x/2)) := by
  obtain ⟨k,go,b⟩ := h.route t D
  by_cases ok : k ≤ 1 → (∑ x,D x) ≤ Fintype.card V-1+k+(∑ x,D x/2)
  · exact ⟨k,go,b,ok⟩
  push Not at ok
  refine ⟨2,?_,by omega,by omega⟩
  have base : ∀ A : Config V, Fintype.card V ≤ ∑ x,A x → Solvable G A t :=
    fun A ha => h.sufficient (by omega) A ha t
  by_contra fail
  have zero : D t = 0 := by
    by_contra! pos
    have le : pile t 1 ≤ D := by
      intro x
      by_cases e : x=t <;> simp [pile,e]; omega
    have eq : pile t 1+(D-pile t 1) = D := by
      ext x
      exact Nat.add_sub_of_le (le x)
    have mass := congrArg (fun C : Config V => ∑ x,C x) eq
    simp only [Pi.add_apply,sum_add_distrib] at mass
    rw [show (∑ x,pile t 1 x)=1 by simp [pile]] at mass
    have both := (Produces.of_le (le_refl (pile t 1))).add (base (D-pile t 1) (by omega))
    rw [eq,fuel_join] at both
    exact fail both
  have bd (v : V) (_ : v ∈ univ) : D v + pile t 1 v ≤ 2*(D v/2)+1 := by
    by_cases e : v=t
    · subst v; simp [pile,zero]
    simp [pile,e]; omega
  have pairs := sum_le_sum bd
  rw [sum_add_distrib,sum_add_distrib,← mul_sum] at pairs
  simp [pile] at pairs
  have size : Fintype.card V+3 = ∑ x,D x := by omega
  have low : (∑ x,D x/2) ≤ 2 := by omega
  obtain ⟨_,near,far⟩ := tight_block base size low fail
  rcases h t with deg|⟨z,⟨f⟩⟩
  · have cap (v : V) (_ : v ∈ univ) : D v ≤ 1 := by
      by_cases e : v=t
      · subst v; omega
      by_cases edge : G.Adj v t
      · exact near v edge
      obtain ⟨A,cnt,use⟩ := deg v e edge
      obtain ⟨a,ha⟩ := card_pos.mp (show 0<A.card by omega)
      exact far v a (use a ha).1 (use a ha).2
    have small := sum_le_sum cap
    simp at small
    omega
  exact fail (f.last size low zero near far)

theorem CrossFamily.odd_two (h : CrossFamily G) (large : 12 ≤ Fintype.card V)
    (t : V) (D : Config V) (big : Fintype.card V < ∑ x,(D x+1)/2) :
    Produces G D (pile t 2) := by
  obtain ⟨k,go,_,cap⟩ := h.tight_route large t D
  have two : 2 ≤ k := by
    by_contra! small
    have eq : (∑ x,D x) = (∑ x,(D x+1)/2)+(∑ x,D x/2) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun x _ => by omega
    have := cap (by omega)
    omega
  apply go.trans (Produces.of_le ?_)
  intro x
  by_cases e : x=t <;> simp [pile,e,two]

#print axioms CrossFamily.tight_route
#print axioms CrossFamily.odd_two
end Pebbling
