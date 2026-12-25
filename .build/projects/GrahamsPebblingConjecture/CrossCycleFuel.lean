import CrossOmit
namespace Pebbling
open SimpleGraph Finset
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph I}
    {t z : I} {r : V} {C : Config (V × I)}

omit [Fintype I] in
theorem cycle_limits {c : Config I} {a b : I}
    (zb : H.Adj z b) (ba : H.Adj b a) (last : H.Adj a t)
    (za : z ≠ a) (fail : ¬ Solvable H c t) :
    c b+c z/2 ≤ 3 ∧ (2 ≤ c b+c z/2 → c a = 0) := by
  constructor
  · by_contra! many
    apply fail
    refine (cross_pool {z} (by simpa using zb)).trans
      ((Produces.of_le ?_).trans ((Produces.pairs ba 2).trans (Produces.move last)))
    intro x
    by_cases eq : x=b <;> simp [pile,eq]; omega
  intro many
  by_contra! pos
  apply fail
  by_cases two : 2 ≤ c b
  · have go := (Produces.move ba).add (Produces.of_le (le_refl (pile a 1)))
    rw [fuel_join] at go
    refine (Produces.of_le ?_).trans (go.trans (Produces.move last))
    intro x
    by_cases e : x=b
    · subst x; simp [pile,ba.ne]; omega
    by_cases d : x=a <;> simp [pile,e,d,ba.ne.symm]; omega
  have go := ((Produces.pairs zb (2-c b)).add (Produces.of_le (le_refl (pile b (c b)))))
  rw [fuel_join,show 2-c b+c b=2 by omega] at go
  have step := (go.trans (Produces.move ba)).add (Produces.of_le (le_refl (pile a 1)))
  rw [fuel_join] at step
  refine (Produces.of_le ?_).trans (step.trans (Produces.move last))
  intro x
  by_cases e : x=z
  · subst x; simp [pile,zb.ne,za]; omega
  by_cases f : x=b
  · subst x; simp [pile,e,ba.ne]
  by_cases d : x=a <;> simp [pile,e,f,d,ba.ne.symm,Ne.symm za]; omega

theorem cycle_credit (h : CrossFamily G) (large : 8 ≤ Fintype.card V)
    (bad : ¬ Solvable (G □ H) C (r,t)) {k : ℕ}
    (go : Produces G (fiberAt C z) (pile r k)) :
    ∃ c : Config I, ¬ Solvable H c t ∧ c z = k ∧
    ∀ i, i ≠ z → (Fintype.card V ≤ layerCost C i → 1 ≤ c i) ∧
      (Fintype.card V < layerCost C i → 2 ≤ c i) := by
  let c : Config I := fun i => if i=z then k else
    if Fintype.card V < layerCost C i then 2 else
    if Fintype.card V ≤ layerCost C i then 1 else 0
  refine ⟨c,?_,by simp [c],?_⟩
  · intro win
    apply bad
    apply independent_fiber_delivery C c _ win
    intro i
    change Produces G (fiberAt C i) (pile r (c i))
    unfold c
    split
    · next e => subst i; exact go
    split
    · next big => exact h.oddEight large r _ big
    split
    · next big =>
      apply h.sufficient large
      apply le_trans big
      exact sum_le_sum fun x _ => show (fiberAt C i x+1)/2 ≤ fiberAt C i x by omega
    exact Produces.of_le (by intro x; simp [pile])
  intro i ne
  simp only [c,ne,ite_false]
  split_ifs <;> omega

end Pebbling
#print axioms Pebbling.cycle_limits
#print axioms Pebbling.cycle_credit
