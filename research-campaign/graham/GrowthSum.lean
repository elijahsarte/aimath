import Mathlib.Algebra.Order.BigOperators.Group.Finset

/- OpenAI Codex. Incidence double count of the terminal donor family. -/
namespace Pebbling.GrowthSum
open Finset

theorem cap_sum {Y : Type*} (B : Finset Y) (r : Y → ℕ) :
    min 2 (∑ y ∈ B, r y) ≤ ∑ y ∈ B, min 2 (r y) := by
  classical
  induction B using Finset.induction_on with
  | empty => simp
  | @insert y B hy ih =>
    rw [sum_insert hy, sum_insert hy]
    omega

theorem obstruction {X Y : Type*} (A : Finset X) (B : Finset Y)
    (E N H Z S P : ℕ)
    (r : X → Y → ℕ) (loss : X → ℕ) (deficit extra : Y → ℕ)
    (active : E+N ≤ A.card+P) (reserved : P≤Z)
    (routes : ∀ x ∈ A, 2 ≤ loss x + ∑ y ∈ B, r x y)
    (vacancies : (∑ x ∈ A, loss x) ≤ 2*H+S)
    (terminal : ∀ y ∈ B, (∑ x ∈ A, min 2 (r x y)) ≤ deficit y + extra y)
    (parents : (∑ y ∈ B, extra y) ≤ 2*N)
    (slack : (∑ y ∈ B, deficit y)+2*Z+2*S+2*H+4≤2*E) :
    False := by
  have lower : (∑ _x ∈ A, (2:ℕ)) ≤
      ∑ x ∈ A, (loss x + ∑ y ∈ B, min 2 (r x y)) := by
    apply sum_le_sum
    intro x hx
    have := routes x hx
    have := cap_sum B (r x)
    omega
  have upper := sum_le_sum terminal
  rw [sum_add_distrib, sum_comm (s := A) (t := B)] at lower
  rw [sum_add_distrib] at upper
  have twice : (∑ _x ∈ A, (2:ℕ)) = A.card + A.card := by
    change (∑ _x ∈ A, ((1:ℕ)+1)) = _
    rw [sum_add_distrib]
    simp
  rw [twice] at lower
  omega

#print axioms cap_sum
#print axioms obstruction
end Pebbling.GrowthSum
