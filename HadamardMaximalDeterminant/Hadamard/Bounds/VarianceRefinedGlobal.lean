module

public import Hadamard.Bounds.VarianceGlobal
public import Hadamard.Bounds.VarianceRefinedScalar
@[expose] public section

namespace Hadamard
open scoped BigOperators

theorem order23_refined_variance_global_upper {A : ZMatrix 23} (hA : IsSign A) :
    score A ≤ 2^22*995418444 := by
  let G : Matrix (Fin 23) (Fin 23) ℝ := (gram A).map (fun x : ℤ => (x : ℝ))
  have hg : G.PosSemidef := real_gram_psd A
  let h := hg.isHermitian
  have hs : (∑ i, h.eigenvalues i) = 529 ∧ 506 ≤ ∑ i, (h.eigenvalues i-23)^2 := gram23_spectral_variance hA
  have hb := variance23_refined_product_ceiling h.eigenvalues hg.eigenvalues_nonneg hs.1 hs.2
  have hd : G.det = ∏ i, h.eigenvalues i := by simpa using h.det_eq_prod_eigenvalues
  have hdet : G.det = ((A.det : ℝ)*(A.det : ℝ)) := by
    change ((gram A).map (fun x : ℤ => (x : ℝ))).det = _
    rw [← Int.cast_det, gram_det, Int.cast_mul]
  rw [← hd, hdet] at hb
  have ha : ((score A * score A : ℕ) : ℤ) = A.det*A.det := by
    simpa only [score, Int.natAbs_mul] using Int.natAbs_of_nonneg (mul_self_nonneg A.det)
  have hi : A.det*A.det < ((2^22*995418445 : ℕ) : ℤ)^2 := by exact_mod_cast hb
  rw [← ha] at hi
  have hn : score A*score A < (2^22*995418445 : ℕ)^2 := by exact_mod_cast hi
  rw [score_factor_two hA] at hn ⊢
  by_contra hnot
  have hk : 995418445 ≤ score (differenceCore (n := 22) A) := by omega
  have hm := Nat.mul_le_mul_left (2^22) hk
  have hmul := Nat.mul_le_mul hm hm
  rw [pow_two] at hn
  exact (not_lt_of_ge hmul) hn


end Hadamard
