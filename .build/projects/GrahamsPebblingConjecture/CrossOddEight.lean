import CrossOddLayer
namespace Pebbling
open Finset SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : Config V} {t z : V}

theorem CrossFamily.oddEight (h : CrossFamily G) (large : 8 ≤ Fintype.card V)
    (t : V) (D : Config V) (big : Fintype.card V < ceilingMass D) :
    Produces G D (pile t 2) := by
  have massEq : (∑ x,D x) = ceilingMass D + (∑ x,D x/2) := by
    unfold ceilingMass
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => by omega
  have base : ∀ A : Config V, Fintype.card V ≤ ∑ x,A x → Solvable G A t :=
    fun A ha => h.sufficient (by omega) A ha t
  by_contra fail
  by_cases many : Fintype.card V+4 ≤ ∑ x,D x
  · rcases h t with deg|⟨z,⟨f⟩⟩
    · exact fail (cheap_dense_double le_rfl (deg.cheap le_rfl) deg.fan.double D big)
    apply fail
    apply f.oddResidual D large big (by omega)
    rintro ⟨A,le,_,cost,go⟩
    have eq : A+(D-A) = D := by
      ext x
      exact Nat.add_sub_of_le (le x)
    have mass := congrArg (fun C : Config V => ∑ x,C x) eq
    simp only [Pi.add_apply,sum_add_distrib] at mass
    have both := go.add (base (D-A) (by omega))
    rw [eq,fuel_join] at both
    exact fail both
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

end Pebbling
#print axioms Pebbling.CrossFamily.oddEight
