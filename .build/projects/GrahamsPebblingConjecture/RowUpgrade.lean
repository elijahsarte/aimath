import CeilingPartner

namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V} {t : I}

omit [Fintype V] in
theorem upgrade_row (C : Config (V × I)) (q : Config I) (goal : ℕ)
    (route : ∀ i, Produces G (fun v => C (v,i)) (pile r (q i)))
    (finish : ∀ D : Config I, (∑ i, q i)+1 ≤ ∑ i, D i → Produces H D (pile t goal))
    {i j : I} (edge : H.Adj i j) (x : V) (pair : 2 ≤ C (x,i))
    (keep : Produces G ((fun v => C (v,i)) - pile x 2) (pile r (q i)))
    (gain : Produces G ((fun v => C (v,j)) + pile x 1) (pile r (q j+1))) :
    Produces (G □ H) C (pile (r,t) goal) := by
  let R := C - pile (x,i) 2
  have eq : R + pile (x,i) 2 = C := by
    ext z
    apply Nat.sub_add_cancel
    by_cases e : z = (x,i) <;> simp [e,pile,pair]
  have move := (Produces.of_le (G := G □ H) (le_refl R)).add
    (Produces.move (v := (x,i)) (w := (x,j)) (boxProd_adj_right.mpr edge))
  rw [eq] at move
  apply move.trans
  apply independent_fiber_packet_delivery _ (q+pile j 1) goal _ (finish _ (by simp [sum_add_distrib,pile]))
  intro k
  by_cases ki : k = i
  · subst k
    simpa [R,pile,edge.ne,Pi.sub_def,Prod.ext_iff] using keep
  by_cases kj : k = j
  · subst k
    simpa [R,pile,edge.ne.symm,Pi.add_def,Prod.ext_iff] using gain
  simpa [R,pile,ki,kj,Prod.ext_iff] using route k

omit [DecidableEq I] in
theorem exact_budget {q cost : I → ℕ} (le : ∀ i, q i ≤ cost i)
    (tight : (∑ i, cost i) ≤ ∑ i, q i) (i : I) : q i = cost i := by
  by_contra ne
  exact (not_lt_of_ge tight) (sum_lt_sum (fun j _ => le j)
    ⟨i,mem_univ i,lt_of_le_of_ne (le i) ne⟩)

theorem frame_pair (f : Row.Frame G r) (D : Config V)
    (big : 5 < ∑ v, D v) : ∃ v, 2 ≤ D v := by
  by_contra! small
  have all : (univ : Finset V) = {r,f.a,f.i,f.j,f.b} := by
    ext v
    simp only [mem_univ,true_iff,mem_insert,mem_singleton]
    exact f.cover v
  have size : Fintype.card V ≤ 5 := by
    rw [← card_univ,all]
    exact le_trans (card_insert_le ..) (by
      have := card_insert_le f.a ({f.i,f.j,f.b} : Finset V)
      have := card_insert_le f.i ({f.j,f.b} : Finset V)
      have := card_insert_le f.j ({f.b} : Finset V)
      simp only [card_singleton] at *
      omega)
  have le := sum_le_sum (s := univ) (f := D) (g := fun _ => 1)
    fun v _ => Nat.le_of_lt_succ (small v)
  simp at le
  omega

omit [DecidableEq I] in
theorem active_credit (q : Config I) (big : 0 < ∑ i, q i) : ∃ i, 0 < q i := by
  by_contra! small
  have zero : (∑ i, q i) = 0 := sum_eq_zero fun i _ => by have := small i; omega
  omega

theorem remove_pair_mass (D : Config V) (x : V) (pair : 2 ≤ D x) :
    (∑ v, (D-pile x 2) v)+2 = ∑ v, D v ∧
    ceilingMass (D-pile x 2)+1 = ceilingMass D := by
  constructor
  · have h : (∑ v, pile x 2 v) = 2 := by simp [pile]
    rw [← h,← sum_add_distrib]
    apply sum_congr rfl
    intro v _
    by_cases e : v = x <;> simp [pile,e]
    omega
  · have h : (∑ v, pile x 1 v) = 1 := by simp [pile]
    unfold ceilingMass
    conv_lhs => rhs; rw [← h]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro v _
    by_cases e : v = x <;> simp [pile,e]
    omega

end Pebbling
#print axioms Pebbling.upgrade_row
