import CrossRebate
namespace Pebbling
open Finset SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {D : Config V} {t a b z : V}

theorem tight_full (size : Fintype.card V+3 = ∑ x,D x)
    (low : (∑ x,D x/2) ≤ 2) (zero : D t = 0) (x : V) (ne : x ≠ t) :
    1 ≤ D x ∧ D x = 2*(D x/2)+1 := by
  have bd (v : V) (_ : v ∈ univ) : D v + pile t 1 v ≤ 2*(D v/2)+1 := by
    by_cases e : v=t
    · subst v; simp [pile,zero]
    simp [pile,e]; omega
  have eq : (∑ v,(D v + pile t 1 v)) = ∑ v,(2*(D v/2)+1) := by
    apply le_antisymm (sum_le_sum bd)
    rw [sum_add_distrib,sum_add_distrib,← mul_sum]
    simp [pile,← size]
    omega
  have point := (sum_eq_sum_iff_of_le bd).mp eq x (mem_univ _)
  simp [pile,ne] at point
  omega

theorem tight_remove (base : ∀ A : Config V, Fintype.card V ≤ ∑ x,A x → Solvable G A t)
    (size : Fintype.card V+3 = ∑ x,D x)
    (fail : ¬Produces G D (pile t 2)) (R : Config V) (le : R ≤ D)
    (cost : (∑ x,R x) ≤ 3) (go : Solvable G R t) : False := by
  have eq : R+(D-R) = D := by
    ext v
    exact Nat.add_sub_of_le (le v)
  have mass := congrArg (fun C : Config V => ∑ v,C v) eq
  simp only [Pi.add_apply,sum_add_distrib] at mass
  have both := go.add (base (D-R) (by omega))
  rw [eq,fuel_join] at both
  exact fail both

theorem tight_block (base : ∀ A : Config V, Fintype.card V ≤ ∑ x,A x → Solvable G A t)
    (size : Fintype.card V+3 = ∑ x,D x)
    (low : (∑ x,D x/2) ≤ 2) (fail : ¬Produces G D (pile t 2)) :
    D t = 0 ∧ (∀ a, G.Adj a t → D a ≤ 1) ∧
    ∀ b a, G.Adj b a → G.Adj a t → D b ≤ 1 := by
  have zero : D t = 0 := by
    by_contra! big
    refine tight_remove base size fail (pile t 1) ?_ (by simp [pile]) (Produces.of_le le_rfl)
    intro x
    by_cases e : x=t <;> simp [pile,e]; omega
  refine ⟨zero,?_,?_⟩
  · intro v edge
    by_contra! big
    refine tight_remove base size fail (pile v 2) ?_ (by simp [pile]) (.move edge)
    intro x
    by_cases e : x=v <;> simp [pile,e]; omega
  intro v w vw wt
  by_contra! big
  have go := (Produces.move vw).add (Produces.of_le (le_refl (pile w 1)))
  rw [fuel_join] at go
  refine tight_remove base size fail _ ?_ (by simp [pile,sum_add_distrib]) (go.trans (.move wt))
  intro x
  by_cases e : x=v
  · subst x; simp [pile,vw.ne]; exact big
  by_cases f : x=w
  · subst x; simp [pile,e]; exact (tight_full size low zero w wt.ne).1
  simp [pile,e,f]

end Pebbling
#print axioms Pebbling.tight_block
