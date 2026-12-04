module

public import Hadamard.Bounds.VarianceScalar
public import Hadamard.Bounds.NonTemplate
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- Odd Gram entries yield a strict Frobenius-norm floor, not just a trace.
theorem gram23_frobenius_floor {A : ZMatrix 23} (hA : IsSign A) :
    23*551 ≤ ∑ i, ∑ j, (gram A i j)^2 := by
  have hpoint (i j : Fin 23) : 1+(if i=j then 528 else 0 : ℤ) ≤ (gram A i j)^2 := by
    by_cases h : i=j
    · subst j
      rw [gram_diag hA]
      norm_num
    · have hn : gram A i j ≠ 0 := by
        exact odd_order_no_orthogonality (hA i) (hA j) (by decide)
      have hh : gram A i j ≤ -1 ∨ 1 ≤ gram A i j := by omega
      simp only [h, ite_false, add_zero]
      rcases hh with hh | hh
      · have hp := mul_nonneg (show 0 ≤ -gram A i j-1 by omega) (show 0 ≤ -gram A i j+1 by omega)
        nlinarith only [hp]
      · have hp := mul_nonneg (show 0 ≤ gram A i j-1 by omega) (show 0 ≤ gram A i j+1 by omega)
        nlinarith only [hp]
  have hr (i : Fin 23) : (551 : ℤ) ≤ ∑ j, (gram A i j)^2 := by
    calc
      _ = ∑ j : Fin 23, (1+(if i=j then 528 else 0 : ℤ)) := by simp [Finset.sum_add_distrib]
      _ ≤ _ := Finset.sum_le_sum (fun j _ => hpoint i j)
  calc
    _ = ∑ _i : Fin 23, (551 : ℤ) := by norm_num
    _ ≤ _ := Finset.sum_le_sum (fun i _ => hr i)

-- Trace of the square is the sum of squared eigenvalues, using the same
-- unitary diagonalization as the existing spectral determinant proof.
theorem hermitian23_trace_square {G : Matrix (Fin 23) (Fin 23) ℝ}
    (h : G.IsHermitian) : (G*G).trace = ∑ i, (h.eigenvalues i)^2 := by
  let U := h.eigenvectorUnitary
  let D : Matrix (Fin 23) (Fin 23) ℝ := Matrix.diagonal h.eigenvalues
  let f := Unitary.conjStarAlgAut ℝ (Matrix (Fin 23) (Fin 23) ℝ) U
  have he : G = f D := by simpa [f,D,U] using h.spectral_theorem
  have ht (B : Matrix (Fin 23) (Fin 23) ℝ) : (f B).trace = B.trace := by
    change ((Unitary.conjStarAlgAut ℝ _ U) B).trace = _
    rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      Unitary.coe_star_mul_self, Matrix.one_mul]
  calc
    _ = (f (D*D)).trace := by rw [map_mul, ← he]
    _ = (D*D).trace := ht _
    _ = _ := by
      unfold D
      rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
      simp [pow_two]

theorem gram23_spectral_variance {A : ZMatrix 23} (hA : IsSign A) :
    let h := (real_gram_psd A).isHermitian
    (∑ i, h.eigenvalues i) = 529 ∧ 506 ≤ ∑ i, (h.eigenvalues i-23)^2 := by
  let G : Matrix (Fin 23) (Fin 23) ℝ := (gram A).map (fun x : ℤ => (x : ℝ))
  have hG : G.PosSemidef := real_gram_psd A
  let h := hG.isHermitian
  change (∑ i, h.eigenvalues i) = 529 ∧ 506 ≤ ∑ i, (h.eigenvalues i-23)^2
  have ht : G.trace = 529 := by
    unfold Matrix.trace
    change (∑ i : Fin 23, ((gram A i i : ℤ) : ℝ)) = _
    norm_num [gram_diag hA]
  have hs : (∑ i, h.eigenvalues i) = 529 := by
    have htrace : G.trace = ∑ i, h.eigenvalues i := by
      simpa using h.trace_eq_sum_eigenvalues
    rw [← htrace, ht]
  have hsq : (G*G).trace = ∑ i, ∑ j, ((gram A i j : ℤ) : ℝ)^2 := by
    unfold Matrix.trace
    apply Finset.sum_congr rfl
    intro i _
    change (G*G) i i = ∑ j : Fin 23, ((gram A i j : ℤ) : ℝ)^2
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro j _
    change ((gram A i j : ℤ) : ℝ) * ((gram A j i : ℤ) : ℝ) = _
    rw [← gram_symmetry23 A i j, pow_two]
  have hf : (23*551 : ℝ) ≤ (G*G).trace := by
    rw [hsq]
    exact_mod_cast gram23_frobenius_floor hA
  rw [hermitian23_trace_square h] at hf
  refine ⟨hs, ?_⟩
  calc
    506 ≤ (∑ i, (h.eigenvalues i)^2) - 46*(∑ i, h.eigenvalues i)+12167 := by linarith only [hf, hs]
    _ = _ := by
      calc
        _ = ∑ i : Fin 23, ((h.eigenvalues i)^2 - 46*h.eigenvalues i + 529) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          norm_num
        _ = _ := Finset.sum_congr rfl (fun i _ => by ring)

-- Unrestricted order-23 upper bound; the variance argument assumes neither
-- an Ehlich template nor a limit on the number of exceptional correlations.
theorem order23_variance_global_upper {A : ZMatrix 23} (hA : IsSign A) :
    score A ≤ 2^22*997670379 := by
  let G : Matrix (Fin 23) (Fin 23) ℝ := (gram A).map (fun x : ℤ => (x : ℝ))
  have hg : G.PosSemidef := real_gram_psd A
  let h := hg.isHermitian
  have hs : (∑ i, h.eigenvalues i) = 529 ∧ 506 ≤ ∑ i, (h.eigenvalues i-23)^2 := gram23_spectral_variance hA
  have hb := variance23_product_ceiling h.eigenvalues hg.eigenvalues_nonneg hs.1 hs.2
  have hd : G.det = ∏ i, h.eigenvalues i := by simpa using h.det_eq_prod_eigenvalues
  have hdet : G.det = ((A.det : ℝ)*(A.det : ℝ)) := by
    change ((gram A).map (fun x : ℤ => (x : ℝ))).det = _
    rw [← Int.cast_det, gram_det, Int.cast_mul]
  rw [← hd, hdet] at hb
  have ha : ((score A * score A : ℕ) : ℤ) = A.det*A.det := by
    simpa only [score, Int.natAbs_mul] using Int.natAbs_of_nonneg (mul_self_nonneg A.det)
  have hi : A.det*A.det < ((2^22*997670380 : ℕ) : ℤ)^2 := by exact_mod_cast hb
  rw [← ha] at hi
  have hn : score A*score A < (2^22*997670380 : ℕ)^2 := by exact_mod_cast hi
  rw [score_factor_two hA] at hn ⊢
  by_contra hnot
  have hk : 997670380 ≤ score (differenceCore (n := 22) A) := by omega
  have hm := Nat.mul_le_mul_left (2^22) hk
  have hmul := Nat.mul_le_mul hm hm
  rw [pow_two] at hn
  exact (not_lt_of_ge hmul) hn

end Hadamard
