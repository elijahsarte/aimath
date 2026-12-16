import CrossCliques
namespace Pebbling
open Finset SimpleGraph
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph I} {p : ℕ}

theorem CrossFamily.uniform (h : CrossFamily G)
    (base : Sufficient H p) (gap : Fintype.card I < p)
    (large : 8+(7*(Fintype.card I-1)+1)/2 ≤ Fintype.card V) :
    Sufficient (G □ H) (Fintype.card V*p) := by
  apply h.product (by omega) base _ (by omega)
  have le := Nat.mul_le_mul_left (Fintype.card V-8)
    (show 1 ≤ p-Fintype.card I by omega)
  rw [Nat.mul_one] at le
  omega

theorem CrossFamily.short (h : CrossFamily G)
    (base : Sufficient H p) (gap : Fintype.card I < p)
    (reach : ∀ t i, Solvable H (pile i 8) t)
    (large : 36 ≤ Fintype.card V)
    (size : 3*Fintype.card I+1 ≤ Fintype.card V) :
    Sufficient (G □ H) (Fintype.card V*p) := by
  apply h.local_product (by omega) base (fun _ _ => 7) reach
  intro t S
  have cap := Nat.mul_le_mul_right S.card (show 28 ≤ Fintype.card V-8 by omega)
  have many := Nat.mul_le_mul_left (Fintype.card V-4)
    (show Fintype.card I+1 ≤ p by omega)
  rw [Nat.mul_add, Nat.mul_one,Nat.sub_mul,Nat.sub_mul] at many
  rw [sum_const,smul_eq_mul,Nat.mul_comm S.card, Nat.sub_mul]
  have lower := Nat.mul_le_mul_right (Fintype.card I) (show 4 ≤ Fintype.card V by omega)
  omega

end Pebbling
#print axioms Pebbling.CrossFamily.uniform
#print axioms Pebbling.CrossFamily.short
