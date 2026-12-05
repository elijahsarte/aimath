module

public import Hadamard.Bounds.VarianceGlobal
public import Hadamard.Bounds.VarianceParityScalar
public import Hadamard.Bounds.VarianceParityBoost
public import Hadamard.Bounds.RecordAttenuation
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- The parity lattice improves the Frobenius floor as a function of the total Gram sum.
theorem gram23_parity_frobenius {A : ZMatrix 23} (hA : IsSign A)
    (hm : ∀ i j, (gram A i j)%4 = 3) :
    2*totalGram23 A+12627 ≤ ∑ i, ∑ j, (gram A i j)^2 := by
  have hr (i : Fin 23) : 2*(∑ j, gram A i j)+549 ≤ ∑ j, (gram A i j)^2 := by
    have hp (j : Fin 23) : 2*gram A i j+3+(if i=j then 480 else 0 : ℤ) ≤ (gram A i j)^2 := by
      by_cases h : i=j
      · subst j
        rw [gram_diag hA]
        norm_num
      · simpa [h] using mod_four_energy (gram A i j) (hm i j)
    have hh := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 23))) => hp j)
    have hs : 2*(∑ j, gram A i j)+69+480 ≤ ∑ j, (gram A i j)^2 := by
      simpa [Finset.sum_add_distrib, ← Finset.mul_sum] using hh
    omega
  unfold totalGram23
  calc
    _ = ∑ i : Fin 23, (2*(∑ j, gram A i j)+549) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      norm_num
    _ ≤ _ := Finset.sum_le_sum (fun i _ => hr i)

theorem gram23_parity_spectral_variance {A : ZMatrix 23} (hA : IsSign A)
    (hm : ∀ i j, (gram A i j)%4 = 3) (htotal : 223 ≤ totalGram23 A) :
    let h := (real_gram_psd A).isHermitian
    (∑ i, h.eigenvalues i) = 529 ∧ 906 ≤ ∑ i, (h.eigenvalues i-23)^2 := by
  let G : Matrix (Fin 23) (Fin 23) ℝ := (gram A).map (fun x : ℤ => (x : ℝ))
  have hG : G.PosSemidef := real_gram_psd A
  let h := hG.isHermitian
  change (∑ i, h.eigenvalues i) = 529 ∧ 906 ≤ ∑ i, (h.eigenvalues i-23)^2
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
  have hfloor := gram23_parity_frobenius hA hm
  have hfI : (13073 : ℤ) ≤ ∑ i, ∑ j, (gram A i j)^2 := by omega
  have hf : (13073 : ℝ) ≤ (G*G).trace := by
    rw [hsq]
    exact_mod_cast hfI
  rw [hermitian23_trace_square h] at hf
  refine ⟨hs, ?_⟩
  calc
    906 ≤ (∑ i, (h.eigenvalues i)^2) - 46*(∑ i, h.eigenvalues i)+12167 := by linarith only [hf, hs]
    _ = _ := by
      calc
        _ = ∑ i : Fin 23, ((h.eigenvalues i)^2 - 46*h.eigenvalues i + 529) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          norm_num
        _ = _ := Finset.sum_congr rfl (fun i _ => by ring)

theorem order23_parity_high_total_upper {A : ZMatrix 23} (hA : IsSign A)
    (hm : ∀ i j, (gram A i j)%4 = 3) (htotal : 223 ≤ totalGram23 A) :
    score A ≤ 2^22*937913818 := by
  let G : Matrix (Fin 23) (Fin 23) ℝ := (gram A).map (fun x : ℤ => (x : ℝ))
  have hg : G.PosSemidef := real_gram_psd A
  let h := hg.isHermitian
  have hs : (∑ i, h.eigenvalues i) = 529 ∧ 906 ≤ ∑ i, (h.eigenvalues i-23)^2 := gram23_parity_spectral_variance hA hm htotal
  have hb := variance23_parity_product_ceiling h.eigenvalues hg.eigenvalues_nonneg hs.1 hs.2
  have hd : G.det = ∏ i, h.eigenvalues i := by simpa using h.det_eq_prod_eigenvalues
  have hdet : G.det = ((A.det : ℝ)*(A.det : ℝ)) := by
    change ((gram A).map (fun x : ℤ => (x : ℝ))).det = _
    rw [← Int.cast_det, gram_det, Int.cast_mul]
  rw [← hd, hdet] at hb
  have ha : ((score A * score A : ℕ) : ℤ) = A.det*A.det := by
    simpa only [score, Int.natAbs_mul] using Int.natAbs_of_nonneg (mul_self_nonneg A.det)
  have hi : A.det*A.det < ((2^22*937913819 : ℕ) : ℤ)^2 := by exact_mod_cast hb
  rw [← ha] at hi
  have hn : score A*score A < (2^22*937913819 : ℕ)^2 := by exact_mod_cast hi
  rw [score_factor_two hA] at hn ⊢
  by_contra hnot
  have hk : 937913819 ≤ score (differenceCore (n := 22) A) := by omega
  have hmul0 := Nat.mul_le_mul_left (2^22) hk
  have hmul := Nat.mul_le_mul hmul0 hmul0
  rw [pow_two] at hn
  exact (not_lt_of_ge hmul) hn


theorem order23_parity_variance_global_upper {A : ZMatrix 23} (hA : IsSign A) :
    score A ≤ 2^22*937913818 := by
  let B := parityMatrix23 A
  have hB : IsSign B := parityMatrix23_sign hA
  have hm (i j : Fin 23) : (gram B i j)%4 = 3 := by
    have h := odd_normalized_dot_mod_four (hA i) (hA j) (by decide)
    change (gram B i j)%4 = (Fintype.card (Fin 23) : ℤ)%4 at h
    norm_num at h
    exact h
  have hb : score B ≤ 2^22*937913818 := by
    by_cases hc : totalGram23 B ≤ 215
    · have hlow := order23_parity_low_total_upper hB hc
      omega
    · have hmod := totalGram23_mod_eight hB
      have hhigh : 223 ≤ totalGram23 B := by omega
      exact order23_parity_high_total_upper hB hm hhigh
  have hsq : (score B)^2 = (score A)^2 := by
    have h := parityMatrix23_det_sq A
    simpa only [score, pow_two, Int.natAbs_mul] using congrArg Int.natAbs h
  by_contra hn
  have hh : score B < score A := lt_of_le_of_lt hb (by omega)
  have hmul : (score B)^2 < (score A)^2 := by
    exact pow_lt_pow_left₀ hh (Nat.zero_le _) (by decide)
  rw [hsq] at hmul
  exact (lt_irrefl _) hmul

end Hadamard
