module

public import Hadamard.Bounds.ExceptionalGlobal
public import Hadamard.Bounds.TemplateRelabel
public import Hadamard.Bounds.TemplateMoments
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- Exact rank-one boost: amplify the all-ones row direction by 5/4.
def boost23 : ZMatrix 23 := (92 : ℤ) • (1 : ZMatrix 23) + Matrix.of (fun _ _ => 1)
def boosted23 (A : ZMatrix 23) : ZMatrix 23 := boost23 * A
def columnTotal23 (A : ZMatrix 23) (j : Fin 23) : ℤ := ∑ i, A i j
def totalGram23 (A : ZMatrix 23) : ℤ := ∑ i, ∑ j, gram A i j

theorem boosted23_apply (A : ZMatrix 23) (i j : Fin 23) :
    boosted23 A i j = 92*A i j + columnTotal23 A j := by
  unfold boosted23 boost23
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply]
  change (92 : ℤ) • A i j + (∑ k : Fin 23, 1 * A k j) = _
  simp only [smul_eq_mul, one_mul, columnTotal23]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem boost23_det : boost23.det = (92 : ℤ)^22*115 := by
  let U : Matrix (Fin 23) (Fin 1) ℚ := Matrix.of fun _ _ => 1
  let V : Matrix (Fin 1) (Fin 23) ℚ := Matrix.of fun _ _ => (1 : ℚ)/92
  let T : Matrix (Fin 23) (Fin 23) ℚ := (92 : ℚ) • (1 + U*V)
  have he : boost23.map (fun x : ℤ => (x : ℚ)) = T := by
    have hh : ∀ i j : Fin 23, (boost23.map (fun x : ℤ => (x : ℚ))) i j = T i j := by
      intro i
      fin_cases i <;> decide +kernel
    ext i j
    exact hh i j
  have h : (boost23.det : ℚ) = (92 : ℚ)^22*115 := by
    rw [Int.cast_det, he]
    unfold T
    rw [Matrix.det_smul, Matrix.det_one_add_mul_comm, Matrix.det_unique]
    decide +kernel
  exact_mod_cast h

theorem totalGram23_columns (A : ZMatrix 23) :
    totalGram23 A = ∑ j, (columnTotal23 A j)^2 := by
  simpa only [totalGram23, columnTotal23, pow_two] using
    (block_sum_moment A Finset.univ Finset.univ).symm

theorem boosted23_trace {A : ZMatrix 23} (hA : IsSign A) :
    (∑ i, gram (boosted23 A) i i) = 92^2*529+207*totalGram23 A := by
  rw [totalGram23_columns]
  calc
    _ = ∑ i : Fin 23, ∑ j : Fin 23,
        (92^2*(A i j*A i j) + 184*(A i j*columnTotal23 A j) + (columnTotal23 A j)^2) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [gram_apply]
      apply Finset.sum_congr rfl
      intro j _
      rw [boosted23_apply]
      ring
    _ = ∑ j : Fin 23, ∑ i : Fin 23,
        (92^2*(A i j*A i j) + 184*(A i j*columnTotal23 A j) + (columnTotal23 A j)^2) := Finset.sum_comm
    _ = ∑ j : Fin 23, (92^2*23+207*(columnTotal23 A j)^2) := by
      apply Finset.sum_congr rfl
      intro j _
      have hs : (∑ i : Fin 23, A i j*A i j) = 23 := by
        calc
          _ = ∑ _i : Fin 23, (1 : ℤ) := Finset.sum_congr rfl (fun i _ => sign_sq (hA i j))
          _ = _ := by norm_num
      have hc : (∑ i : Fin 23, A i j*columnTotal23 A j) = (columnTotal23 A j)^2 := by
        rw [← Finset.sum_mul, pow_two]
        rfl
      have hconst : (∑ _i : Fin 23, (columnTotal23 A j)^2) = 23*(columnTotal23 A j)^2 := by simp
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs, hc, hconst]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      norm_num

-- Low total Gram energy: the boosted trace controls the full determinant.
theorem order23_low_total_upper {A : ZMatrix 23} (hA : IsSign A)
    (ht : totalGram23 A ≤ 299) : score A ≤ 2^22*1035123970 := by
  have hb := integer_trace_bound (by decide : 0 < 23) (boosted23 A)
  have hdet : (boosted23 A).det = ((92 : ℤ)^22*115)*A.det := by
    rw [boosted23, Matrix.det_mul, boost23_det]
  have htr : (∑ i, gram (boosted23 A) i i) ≤ (92 : ℤ)^2*529+207*299 := by
    rw [boosted23_trace hA]
    linarith only [ht]
  have htrR : ((∑ i, gram (boosted23 A) i i : ℤ) : ℝ) ≤ (92 : ℝ)^2*529+207*299 := by exact_mod_cast htr
  have h0 : (0 : ℝ) ≤ ((∑ i, gram (boosted23 A) i i : ℤ) : ℝ) / 23 := by
    apply div_nonneg _ (by norm_num)
    exact_mod_cast (show (0 : ℤ) ≤ ∑ i, gram (boosted23 A) i i by
      apply Finset.sum_nonneg
      intro i _
      rw [gram_apply]
      exact Finset.sum_nonneg (fun j _ => mul_self_nonneg _))
  have hm : ((∑ i, gram (boosted23 A) i i : ℤ) : ℝ) / 23 ≤ ((92 : ℝ)^2*529+207*299)/23 :=
    div_le_div_of_nonneg_right htrR (by norm_num)
  have h := le_trans hb (pow_le_pow_left₀ h0 hm 23)
  rw [hdet, div_pow, le_div_iff₀ (by positivity : (0 : ℝ) < 23^23)] at h
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at h
  have hi : (23 : ℤ)^23*((92 : ℤ)^22*115)^2*(A.det*A.det) ≤ (92^2*529+207*299)^23 := by
    exact_mod_cast (show (23 : ℝ)^23*((92 : ℝ)^22*115)^2*((A.det : ℝ)*(A.det : ℝ)) ≤
        (92^2*529+207*299)^23 by
      calc
        _ = (((92 : ℝ)^22*115)*(A.det : ℝ))*(((92 : ℝ)^22*115)*(A.det : ℝ))*23^23 := by ring
        _ ≤ _ := h)
  have ha : ((score A * score A : ℕ) : ℤ) = A.det*A.det := by
    simpa only [score, Int.natAbs_mul] using Int.natAbs_of_nonneg (mul_self_nonneg A.det)
  rw [← ha] at hi
  have hn : (23 : ℕ)^23*(92^22*115)^2*(score A*score A) ≤ (92^2*529+207*299)^23 := by exact_mod_cast hi
  rw [score_factor_two hA] at hn ⊢
  by_contra hnot
  have hk : 1035123971 ≤ score (differenceCore (n := 22) A) := by omega
  have hp := Nat.mul_le_mul_left (2^22) hk
  have hmul := Nat.mul_le_mul_left (23^23*(92^22*115)^2) (Nat.mul_le_mul hp hp)
  have hbad : (92^2*529+207*299 : ℕ)^23 < 23^23*(92^22*115)^2*((2^22*1035123971)*(2^22*1035123971)) := by decide +kernel
  exact (not_lt_of_ge (le_trans hmul hn)) hbad

-- Large energy in the first Gram column: use the full correlation budget.
theorem order23_high_energy_upper {A : ZMatrix 23} (hA : IsSign A)
    (hc : 54 ≤ ∑ i : Fin 22, (projectionCoeff A i.succ)^2) :
    score A ≤ 2^22*1035123970 := by
  have htrace : (∑ i, gram (projectedTail A) i i) ≤ 266432 := by
    have he : (∑ i : Fin 22, gram (projectedTail A) i i) =
        22*(23 : ℤ)^3 - 23*(∑ i : Fin 22, (projectionCoeff A i.succ)^2) := by
      calc
        _ = ∑ i : Fin 22, ((23 : ℤ)^3 - 23*(projectionCoeff A i.succ)^2) := by
          apply Finset.sum_congr rfl
          intro i _
          change gram (projected A) i.succ i.succ = _
          rw [projected_diag hA]
          norm_num
        _ = _ := by simp [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [he]
    linarith only [hc]
  have ht := residual_trace_budget (n := 22) (by decide) A 266432 htrace
  have hi : (22 : ℤ)^22 * (gram (projectedTail A)).det ≤ (266432 : ℤ)^22 := by exact_mod_cast ht
  have hs := projected_gram_split hA
  rw [gram_det, projected_det] at hs
  change (23 : ℤ)^23 * A.det * ((23 : ℤ)^23 * A.det) =
    (23 : ℤ)^3 * (gram (projectedTail A)).det at hs
  have he : (22 : ℤ)^22 * (23 : ℤ)^46 * (A.det*A.det) ≤ (23 : ℤ)^3 * 266432^22 := by
    calc
      _ = (22 : ℤ)^22 * ((23 : ℤ)^23*A.det * ((23 : ℤ)^23*A.det)) := by ring
      _ = (22 : ℤ)^22 * ((23 : ℤ)^3*(gram (projectedTail A)).det) := by rw [hs]
      _ = (23 : ℤ)^3 * ((22 : ℤ)^22*(gram (projectedTail A)).det) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hi (by norm_num)
  have ha : ((score A * score A : ℕ) : ℤ) = A.det*A.det := by
    simpa only [score, Int.natAbs_mul] using Int.natAbs_of_nonneg (mul_self_nonneg A.det)
  rw [← ha] at he
  have h : (22 : ℕ)^22 * 23^46 * (score A * score A) ≤ 23^3 * 266432^22 := by exact_mod_cast he
  rw [score_factor_two hA] at h ⊢
  by_contra hn
  have hk : 1035123971 ≤ score (differenceCore (n := 22) A) := by omega
  have hm := Nat.mul_le_mul_left (2^22) hk
  have hmul := Nat.mul_le_mul_left (22^22*23^46) (Nat.mul_le_mul hm hm)
  have hbad : (23 : ℕ)^3*266432^22 < 22^22*23^46*((2^22*1035123971)*(2^22*1035123971)) := by decide +kernel
  exact (not_lt_of_ge (le_trans hmul h)) hbad

def columnEnergy23 (A : ZMatrix 23) (j : Fin 23) : ℤ := ∑ i, (gram A i j)^2

theorem order23_any_high_energy {A : ZMatrix 23} (hA : IsSign A)
    (j : Fin 23) (hc : 583 ≤ columnEnergy23 A j) : score A ≤ 2^22*1035123970 := by
  let e := Equiv.swap (0 : Fin 23) j
  let B : ZMatrix 23 := A.submatrix e e
  have hB : IsSign B := fun u v => hA (e u) (e v)
  have h0 : e 0 = j := Equiv.swap_apply_left _ _
  have hg : columnEnergy23 B 0 = columnEnergy23 A j := by
    unfold columnEnergy23
    rw [show gram B = (gram A).submatrix e e from gram_reindex23 A e]
    change (∑ i, (gram A (e i) (e 0))^2) = _
    rw [h0]
    exact Equiv.sum_comp e (fun i => (gram A i j)^2)
  have he : columnEnergy23 B 0 = 529+∑ i : Fin 22, (projectionCoeff B i.succ)^2 := by
    unfold columnEnergy23
    rw [Fin.sum_univ_succ, gram_diag hB]
    change (529 : ℤ) + (∑ i : Fin 22, (gram B i.succ 0)^2) = _
    congr 1
  have hh : 54 ≤ ∑ i : Fin 22, (projectionCoeff B i.succ)^2 := by omega
  have hb := order23_high_energy_upper hB hh
  have hd : B.det = A.det := Matrix.det_submatrix_equiv_self e A
  simpa only [score, hd] using hb

-- The discrete lattice x = 3 (mod 4) gives x^2 >= 2x+3.
theorem mod_four_energy (x : ℤ) (hx : x % 4 = 3) : 2*x+3 ≤ x^2 := by
  have hh : x ≤ -1 ∨ 3 ≤ x := by omega
  rcases hh with hh | hh
  · have hp := mul_nonneg (show 0 ≤ -x-1 by omega) (show 0 ≤ 3-x by omega)
    nlinarith only [hp]
  · have hp := mul_nonneg (show 0 ≤ x+1 by omega) (show 0 ≤ x-3 by omega)
    nlinarith only [hp]

theorem low_column_energy_total {A : ZMatrix 23} (hA : IsSign A)
    (hm : ∀ i j, (gram A i j)%4 = 3)
    (hc : ∀ j, columnEnergy23 A j ≤ 582) : totalGram23 A ≤ 299 := by
  have hr (j : Fin 23) : (∑ i, gram A i j) ≤ 13 := by
    have hp (i : Fin 23) : 2*gram A i j+3+(if i=j then 480 else 0) ≤ (gram A i j)^2 := by
      by_cases h : i=j
      · subst i
        rw [gram_diag hA]
        norm_num
      · simpa [h] using mod_four_energy (gram A i j) (hm i j)
    have hs := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 23))) => hp i)
    have hh : 2*(∑ i, gram A i j)+549 ≤ columnEnergy23 A j := by
      unfold columnEnergy23
      have hsum : 2*(∑ i, gram A i j)+69+480 ≤ ∑ i, (gram A i j)^2 := by
        simpa [Finset.sum_add_distrib, ← Finset.mul_sum] using hs
      omega
    have h := hc j
    have hmod : (∑ i : Fin 23, gram A i j) % 4 = 1 := by
      have hx (i : Fin 23) : gram A i j = 4*(gram A i j / 4)+3 := by
        have hm' := hm i j
        omega
      have hsum : (∑ i : Fin 23, gram A i j) =
          4*(∑ i : Fin 23, gram A i j / 4)+69 := by
        calc
          _ = ∑ i : Fin 23, (4*(gram A i j / 4)+3) :=
            Finset.sum_congr rfl (fun i _ => hx i)
          _ = _ := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
            norm_num
      omega
    omega
  unfold totalGram23
  calc
    (∑ i : Fin 23, ∑ j : Fin 23, gram A i j) =
        ∑ j : Fin 23, ∑ i : Fin 23, gram A i j := Finset.sum_comm
    _ ≤ ∑ _j : Fin 23, (13 : ℤ) := Finset.sum_le_sum (fun j _ => hr j)
    _ ≤ 299 := by norm_num

-- Exhaustive unrestricted bound: low total energy or one high-energy column.
theorem order23_energy_global_upper {A : ZMatrix 23} (hA : IsSign A) :
    score A ≤ 2^22*1035123970 := by
  let B := parityMatrix23 A
  have hB : IsSign B := parityMatrix23_sign hA
  have hm (i j : Fin 23) : (gram B i j)%4 = 3 := by
    have h := odd_normalized_dot_mod_four (hA i) (hA j) (by decide)
    change (gram B i j)%4 = (Fintype.card (Fin 23) : ℤ)%4 at h
    norm_num at h
    exact h
  have hb : score B ≤ 2^22*1035123970 := by
    by_cases hc : ∃ j, 583 ≤ columnEnergy23 B j
    · obtain ⟨j,hj⟩ := hc
      exact order23_any_high_energy hB j hj
    · have hsmall (j : Fin 23) : columnEnergy23 B j ≤ 582 := by
        by_contra hn
        exact hc ⟨j, by omega⟩
      exact order23_low_total_upper hB (low_column_energy_total hB hm hsmall)
  have hsq : (score B)^2 = (score A)^2 := by
    have h := parityMatrix23_det_sq A
    simpa only [score, pow_two, Int.natAbs_mul] using congrArg Int.natAbs h
  by_contra hn
  have hh : score B < score A := lt_of_le_of_lt hb (by omega)
  have hmul : (score B)^2 < (score A)^2 := by
    exact pow_lt_pow_left₀ hh (Nat.zero_le _) (by decide)
  rw [hsq] at hmul
  exact (lt_irrefl _) hmul

-- Preserve the R12 numerical target as a consequence of the stronger dichotomy.
theorem order23_energy_r12_upper {A : ZMatrix 23} (hA : IsSign A) :
    score A ≤ 2^22*1039062520 :=
  le_trans (order23_energy_global_upper hA) (by decide +kernel)

end Hadamard
