import TreeRead
import TreeDemand

namespace Pebbling.RootTree
open Finset SimpleGraph
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {r : V} {p : ℕ} {H : SimpleGraph W} {t : W} {T : Shape}

omit [DecidableEq V] in
theorem read_initial (l : Layout H T t) (C : Config (V × W)) :
    initial (readAll l C) = ∑ z, copies l z.2 * C z := by
  simp only [initial,readAll,read_mass,Fintype.sum_prod_type]

theorem transfer_demand (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (l : Layout H T t) (cover : ∀ w, copies l w = 1)
    (C : Config (V × W)) (k : ℕ)
    (large : p * (waste T + 1) + k * (2^height T*p) ≤ ∑ z, C z) :
    Produces (G □ H) C (pile (r,t) (k+1)) := by
  have eq : layoutStock l (readAll l C) = C := by
    ext z
    rw [read_stock,cover,one_mul]
  rw [← eq]
  apply product_demand base two
  simpa only [read_initial,cover,one_mul] using large

theorem transfer_odd (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (l : Layout H T t) (cover : ∀ w, copies l w = 1)
    (C : Config (V × W)) (large : p * (waste T + 1) < ceilingMass C) :
    Produces (G □ H) C (pile (r,t) 2) := by
  have eq : layoutStock l (readAll l C) = C := by
    ext z
    rw [read_stock,cover,one_mul]
  rw [← eq]
  apply product_odd base two
  simpa only [totalUnits,readAll,read_units,cover,one_mul,ceilingMass,Fintype.sum_prod_type] using large

theorem weighted_layout {I : Type*} [Fintype I] {S : I → Shape}
    (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (l : ∀ i, Layout H (S i) t) (simple : ∀ i w, copies (l i) w ≤ 1)
    (a : I → ℕ) (m k : ℕ) (cover : ∀ w, m ≤ ∑ i, a i * copies (l i) w)
    (C : Config (V × W))
    (large : (∑ i, a i * (p * (waste (S i) + 1) + k * (2^height (S i)*p) - 1)) <
      m * ∑ z, C z) : Produces (G □ H) C (pile (r,t) (k+1)) := by
  by_contra fail
  have bound (i : I) : (∑ z, copies (l i) z.2 * C z) ≤
      p * (waste (S i) + 1) + k * (2^height (S i)*p) - 1 := by
    by_contra! h
    apply fail
    have fits : layoutStock (l i) (readAll (l i) C) ≤ C := by
      intro z
      rw [read_stock]
      simpa using Nat.mul_le_mul_right (C z) (simple i z.2)
    refine (Produces.of_le fits).trans (product_demand base two _ _ _ ?_)
    rw [read_initial]
    omega
  have upper := sum_le_sum (s := univ) fun i _ => Nat.mul_le_mul_left (a i) (bound i)
  apply (not_le_of_gt large)
  apply le_trans _ upper
  simp only [mul_sum,← Nat.mul_assoc]
  rw [sum_comm (f := fun i z => a i * copies (l i) z.2 * C z)]
  apply sum_le_sum
  intro z _
  rw [← sum_mul]
  exact Nat.mul_le_mul_right _ (cover _)

end Pebbling.RootTree
#print axioms Pebbling.RootTree.transfer_demand
#print axioms Pebbling.RootTree.transfer_odd
#print axioms Pebbling.RootTree.weighted_layout
