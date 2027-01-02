import ThirdClosed
namespace Pebbling
open SimpleGraph

variable {I : Type*} [DecidableEq I] [Fintype I]
    {H : SimpleGraph I} {t : I} {d j n b : ℕ} [DecidableRel H.Adj]

theorem ThirdClosed.product (h : ThirdClosed H t n b d j)
    (budget : 4*n*5^j+b*4^j ≤ b*5^j+4*n*4^j+slopeSaving (d+5) j)
    (C : Config I) (size : b*5^j ≤ ∑ i,C i) : Solvable H C t := by
  obtain ⟨_,p,tower,eq⟩ := h
  exact tower.base C (by omega)

theorem ThirdClosed.uniform (h : ThirdClosed H t n b d j)
    (ratio : 4*n ≤ b)
    (C : Config I) (size : b*5^j ≤ ∑ i,C i) : Solvable H C t := by
  apply h.product _ C size
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le ratio
  have le : 4^j ≤ (5:ℕ)^j := Nat.pow_le_pow_left (by decide) j
  have := Nat.mul_le_mul_left a le
  rw [ha,Nat.add_mul,Nat.add_mul]
  omega

end Pebbling
#print axioms Pebbling.ThirdClosed.product
#print axioms Pebbling.ThirdClosed.uniform
