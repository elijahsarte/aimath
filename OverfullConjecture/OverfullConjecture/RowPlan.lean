module
public import Init

@[expose] public section

namespace OverfullConjecture.Quota.Star

/-- A row stores its value and its support size minus value. -/
inductive RowPlan (r n : Nat) : Nat → Nat → Nat → Prop where
  | nil : RowPlan r n 0 0 0
  | cons {m b z v e : Nat} : v ≤ r*e → v+e ≤ n →
      RowPlan r n m b z → RowPlan r n (m+1) (b+v) (z+e)

namespace RowPlan

variable {r h t m b z : Nat}

private theorem upper (ht : t ≤ r)
    (p : RowPlan r (r*h+h+t+1) m b z) :
    b ≤ r*z ∧ b ≤ t*z+(r-t)*h*m ∧ b ≤ (r*h+t)*m := by
  induction p with
  | nil => simp
  | @cons m b z v e hv hn _ ih =>
    have a : v ≤ t*e+(r-t)*h ∧ v ≤ r*h+t := by
      have eq : t*h+(r-t)*h = r*h := by
        rw [← Nat.add_mul, Nat.add_sub_of_le ht]
      by_cases he : e ≤ h
      · have le := Nat.mul_le_mul_left (r-t) he
        have le' := Nat.mul_le_mul_left r he
        have : t*e+(r-t)*e = r*e := by
          rw [← Nat.add_mul, Nat.add_sub_of_le ht]
        omega
      · have := Nat.mul_le_mul_left t (show h+1 ≤ e by omega)
        rw [Nat.mul_succ] at this
        omega
    simp only [Nat.mul_add, Nat.mul_succ]
    omega

private theorem distribute {f p : Nat} (ht : t ≤ r)
    (hf : f ≤ h*m) (hp : p ≤ m) (hb : b ≤ r*f+t*p) :
    RowPlan r (r*h+h+t+1) m b (f+p) := by
  induction m generalizing f p b with
  | zero =>
    simp at hf hp
    subst f p
    simp at hb
    subst b
    exact .nil
  | succ m ih =>
    let i := min f h
    let j := min p 1
    let v := min b (r*i+t*j)
    have hi : i ≤ h := Nat.min_le_right _ _
    have hj : j ≤ 1 := Nat.min_le_right _ _
    have ev : v ≤ r*i+t*j := Nat.min_le_right _ _
    have dens : v ≤ r*(i+j) := by
      rw [Nat.mul_add]
      have := Nat.mul_le_mul_right j ht
      omega
    have size : v+(i+j) ≤ r*h+h+t+1 := by
      have := Nat.mul_le_mul_left r hi
      have aux := Nat.mul_le_mul_left t hj
      rw [Nat.mul_one] at aux
      omega
    have rest : b-v ≤ r*(f-i)+t*(p-j) := by
      rw [Nat.mul_sub, Nat.mul_sub]
      unfold v
      omega
    rw [Nat.mul_succ] at hf
    have tail := ih (f := f-i) (p := p-j) (b := b-v)
      (by unfold i; omega) (by unfold j; omega) rest
    have plan := RowPlan.cons dens size tail
    rwa [show b-v+v = b by unfold v; omega,
      show f-i+(p-j)+(i+j) = f+p by unfold i j; omega] at plan

/-- Exact feasibility under simultaneous row and overhead budgets.
Zero rows are padding. The order is (r+1)*h+t+1. -/
theorem feasible_iff (ht : t ≤ r) :
    (∃ e ≤ z, RowPlan r (r*h+h+t+1) m b e) ↔
    b ≤ r*z ∧ b ≤ t*z+(r-t)*h*m ∧ b ≤ (r*h+t)*m := by
  constructor
  · rintro ⟨e,he,p⟩
    have := upper ht p
    have hr := Nat.mul_le_mul_left r he
    have ht' := Nat.mul_le_mul_left t he
    omega
  rintro ⟨a,c,d⟩
  by_cases le : z ≤ h*m
  · exact ⟨z+0, by omega, distribute ht le (Nat.zero_le _) (by simpa using a)⟩
  let p := min (z-h*m) m
  refine ⟨h*m+p, by unfold p; omega, distribute ht (Nat.le_refl _) (Nat.min_le_right _ _) ?_⟩
  unfold p
  by_cases small : z-h*m ≤ m
  · rw [Nat.min_eq_left small, Nat.mul_sub]
    have eq : t*(h*m)+(r-t)*h*m = r*(h*m) := by
      rw [Nat.mul_assoc (r-t), ← Nat.add_mul, Nat.add_sub_of_le ht]
    omega
  · rw [Nat.min_eq_right (by omega), ← Nat.mul_assoc, ← Nat.add_mul]
    exact d

end RowPlan
end OverfullConjecture.Quota.Star
