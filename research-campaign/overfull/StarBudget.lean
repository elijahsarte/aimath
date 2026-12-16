import Std
namespace OverfullStar

theorem port_gap (k j U V : Nat) (large : 6*j+5 ≤ k)
    (sum : U+V+j=k) (sat : k ≤ U+2*j) :
    3 < U ∧ V+1 < U := by omega

theorem strict_drop (p q : Nat) (gap : q+1 < p) :
    (p-1)*(p-1)+(q+1)*(q+1) < p*p+q*q := by
  have e : p = (p-1)+1 := by omega
  have eq : p*p = ((p-1)+1)*((p-1)+1) := congrArg (fun z => z*z) e
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at eq ⊢
  omega

theorem star_budget (k j U V r s h outside : Nat)
    (many : 2 ≤ r) (ordinary : U+V+j=k)
    (degree : U+j+r ≤ k)
    (sat : k ≤ U+2*j)
    (leaves : (r-1)*V+2*s ≤ outside)
    (total : U+j+V+h+outside ≤ k+2*j) :
    r ≤ V ∧ V ≤ j ∧ (r-1)*r+h+2*s ≤ 2*j ∧
    r+1+s ≤ j+2 ∧ (3 ≤ r → r+1+s ≤ j+1) := by
  have low : r ≤ V := by omega
  have p := Nat.mul_le_mul_left (r-1) low
  have q := Nat.mul_le_mul_left (r-1) many
  refine ⟨low, by omega, by omega, by omega, ?_⟩
  intro three
  have := Nat.mul_le_mul_left (r-1) three
  omega

end OverfullStar
#print axioms OverfullStar.port_gap
#print axioms OverfullStar.strict_drop
#print axioms OverfullStar.star_budget
