module

public import Hadamard.Bounds.TemplateBridge
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- A scaled inverse of a perturbed template is still constant on the refined
-- block pairs once the two edited endpoints are isolated as singleton blocks.
def groupedInverse {r b : ℕ} (label : Fin r → Fin b) (M : ZMatrix b) (D : ℤ) : ZMatrix r :=
  Matrix.of fun i j => (if i = j then D else 0) - M (label i) (label j)

def groupedQuad {b : ℕ} (M : ZMatrix b) (s : Fin b → ℤ) : ℤ :=
  ∑ u, ∑ v, M u v * s u * s v

-- General compression of a quadratic form using finite fibers. No assumption
-- that the coefficient matrix is rank one, or that the Gram is a pure template.
theorem grouped_inverse_quadratic {r b : ℕ} (label : Fin r → Fin b)
    (M : ZMatrix b) (D : ℤ) (x : Fin r → ℤ) :
    (∑ k, (∑ i, x i * groupedInverse label M D i k) * x k) =
      D * (∑ i, x i^2) - groupedQuad M (labelSum label x) := by
  let s := labelSum label x
  have hi (k : Fin r) : (∑ i, x i * groupedInverse label M D i k) =
      D*x k - ∑ u, M u (label k)*s u := by
    calc
      _ = (∑ i : Fin r, if i = k then D*x i else 0) -
          ∑ i : Fin r, M (label i) (label k)*x i := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        simp only [groupedInverse, Matrix.of_apply]
        split <;> ring
      _ = _ := by
        rw [weighted_label_sum label x (fun u => M u (label k))]
        simp [s]
  have hquad : (∑ k : Fin r, (∑ u : Fin b, M u (label k)*s u)*x k) =
      groupedQuad M s := by
    calc
      _ = ∑ k : Fin r, ∑ u : Fin b, (M u (label k)*s u)*x k := by
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.sum_mul]
      _ = ∑ u : Fin b, ∑ k : Fin r, (M u (label k)*s u)*x k := Finset.sum_comm
      _ = _ := by
        unfold groupedQuad
        apply Finset.sum_congr rfl
        intro u _
        exact weighted_label_sum label x (fun v => M u v*s u)
  calc
    _ = ∑ k : Fin r, (D*x k^2 - (∑ u : Fin b, M u (label k)*s u)*x k) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [hi]
      ring
    _ = D*(∑ k : Fin r, x k^2) - groupedQuad M s := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hquad]

-- Exact inverse-column equation for every sign realization at order 23.
theorem grouped_profile_equation {b : ℕ} (A : ZMatrix 23) (label : Fin 23 → Fin b)
    (M : ZMatrix b) (D : ℤ) (hA : IsSign A) (hd : A.det ≠ 0)
    (hK : gram A * groupedInverse label M D = (20*D) • (1 : ZMatrix 23))
    (j : Fin 23) : groupedQuad M (labelSum label (fun i => A i j)) = 3*D := by
  have h := integer_inverse_column A (groupedInverse label M D) (20*D) hd hK j
  rw [grouped_inverse_quadratic] at h
  have hs : (∑ i : Fin 23, (A i j)^2) = 23 := by
    calc
      _ = ∑ _i : Fin 23, (1 : ℤ) := Finset.sum_congr rfl (fun i _ => by
        rw [pow_two]; exact sign_sq (hA i j))
      _ = _ := by simp
  rw [hs] at h
  linarith only [h]

end Hadamard
