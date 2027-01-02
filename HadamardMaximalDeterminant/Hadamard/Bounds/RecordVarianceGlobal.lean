module

public import Hadamard.Bounds.VarianceGlobal
public import Hadamard.Bounds.RecordVarianceScalar
@[expose] public section

namespace Hadamard
open scoped BigOperators

theorem gram23_record_spectral_variance {A : ZMatrix 23} (hA : IsSign A)
    (hF : (16065 : ℤ) ≤ ∑ i, ∑ j, (gram A i j)^2) :
    let h := (real_gram_psd A).isHermitian
    (∑ i, h.eigenvalues i) = 529 ∧ 3898 ≤ ∑ i, (h.eigenvalues i-23)^2 := by
  let G : Matrix (Fin 23) (Fin 23) ℝ := (gram A).map (fun x : ℤ => (x : ℝ))
  have hG : G.PosSemidef := real_gram_psd A
  let h := hG.isHermitian
  change (∑ i, h.eigenvalues i) = 529 ∧ 3898 ≤ ∑ i, (h.eigenvalues i-23)^2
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
  have hf : (16065 : ℝ) ≤ (G*G).trace := by
    rw [hsq]
    exact_mod_cast hF
  rw [hermitian23_trace_square h] at hf
  refine ⟨hs, ?_⟩
  calc
    3898 ≤ (∑ i, (h.eigenvalues i)^2) - 46*(∑ i, h.eigenvalues i)+12167 := by linarith only [hf, hs]
    _ = _ := by
      calc
        _ = ∑ i : Fin 23, ((h.eigenvalues i)^2 - 46*h.eigenvalues i + 529) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          norm_num
        _ = _ := Finset.sum_congr rfl (fun i _ => by ring)

theorem order23_high_frobenius_upper {A : ZMatrix 23} (hA : IsSign A)
    (hF : (16065 : ℤ) ≤ ∑ i, ∑ j, (gram A i j)^2) :
    score A ≤ 2^22*661696954 := by
  let G : Matrix (Fin 23) (Fin 23) ℝ := (gram A).map (fun x : ℤ => (x : ℝ))
  have hg : G.PosSemidef := real_gram_psd A
  let h := hg.isHermitian
  have hs : (∑ i, h.eigenvalues i) = 529 ∧ 3898 ≤ ∑ i, (h.eigenvalues i-23)^2 := gram23_record_spectral_variance hA hF
  have hb := variance23_record_product_ceiling h.eigenvalues hg.eigenvalues_nonneg hs.1 hs.2
  have hd : G.det = ∏ i, h.eigenvalues i := by simpa using h.det_eq_prod_eigenvalues
  have hdet : G.det = ((A.det : ℝ)*(A.det : ℝ)) := by
    change ((gram A).map (fun x : ℤ => (x : ℝ))).det = _
    rw [← Int.cast_det, gram_det, Int.cast_mul]
  rw [← hd, hdet] at hb
  have ha : ((score A * score A : ℕ) : ℤ) = A.det*A.det := by
    simpa only [score, Int.natAbs_mul] using Int.natAbs_of_nonneg (mul_self_nonneg A.det)
  have hi : A.det*A.det < ((2^22*661696955 : ℕ) : ℤ)^2 := by exact_mod_cast hb
  rw [← ha] at hi
  have hn : score A*score A < (2^22*661696955 : ℕ)^2 := by exact_mod_cast hi
  rw [score_factor_two hA] at hn ⊢
  by_contra hnot
  have hk : 661696955 ≤ score (differenceCore (n := 22) A) := by omega
  have hm := Nat.mul_le_mul_left (2^22) hk
  have hmul := Nat.mul_le_mul hm hm
  rw [pow_two] at hn
  exact (not_lt_of_ge hmul) hn

-- A sum of 23 column energies, each 7 modulo 8, is 1 modulo 8.
theorem gram23_frobenius_mod_eight {A : ZMatrix 23} (hA : IsSign A) :
    (∑ i, ∑ j, (gram A i j)^2) % 8 = 1 := by
  have ht (j : Fin 23) : columnEnergy23 A j = 8*(columnEnergy23 A j/8)+7 := by
    have hm := columnEnergy23_mod_eight hA j
    omega
  have he : (∑ i, ∑ j, (gram A i j)^2) = 8*(∑ j : Fin 23, columnEnergy23 A j/8)+161 := by
    calc
      _ = ∑ j : Fin 23, columnEnergy23 A j := by
        unfold columnEnergy23
        exact Finset.sum_comm
      _ = ∑ j : Fin 23, (8*(columnEnergy23 A j/8)+7) := Finset.sum_congr rfl (fun j _ => ht j)
      _ = _ := by simp [Finset.sum_add_distrib, ← Finset.mul_sum]
  omega

-- An above-record determinant forces a global Frobenius budget, not just a
-- separate bound on every Gram column.
theorem order23_above_record_frobenius_cap {A : ZMatrix 23} (hA : IsSign A)
    (hlarge : 2^22*662671875 < score A) :
    (∑ i, ∑ j, (gram A i j)^2) ≤ 16057 := by
  have hlt : (∑ i, ∑ j, (gram A i j)^2) < 16065 := by
    by_contra hn
    have hh := order23_high_frobenius_upper hA (by omega)
    omega
  have hm := gram23_frobenius_mod_eight hA
  omega

-- For every sign matrix, diagonal squares contribute exactly 12167.
theorem order23_above_record_offdiag_budget {A : ZMatrix 23} (hA : IsSign A)
    (hlarge : 2^22*662671875 < score A) :
    (∑ i : Fin 23, ∑ j : Fin 23, (if i=j then 0 else (gram A i j)^2)) ≤ 3890 := by
  have he (i : Fin 23) : (∑ j : Fin 23, (gram A i j)^2) =
      529 + ∑ j : Fin 23, (if i=j then 0 else (gram A i j)^2) := by
    calc
      _ = ∑ j : Fin 23, ((if i=j then 529 else 0 : ℤ) + (if i=j then 0 else (gram A i j)^2)) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : i=j
        · subst j
          rw [gram_diag hA]
          norm_num
        · simp [h]
      _ = _ := by simp [Finset.sum_add_distrib]
  have hs : (∑ i, ∑ j, (gram A i j)^2) = 12167 +
      ∑ i : Fin 23, ∑ j : Fin 23, (if i=j then 0 else (gram A i j)^2) := by
    calc
      _ = ∑ i : Fin 23, (529 + ∑ j : Fin 23, (if i=j then 0 else (gram A i j)^2)) :=
        Finset.sum_congr rfl (fun i _ => he i)
      _ = _ := by norm_num [Finset.sum_add_distrib]
  have hc := order23_above_record_frobenius_cap hA hlarge
  omega

end Hadamard
