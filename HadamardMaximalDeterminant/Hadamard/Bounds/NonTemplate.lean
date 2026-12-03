module

public import Hadamard.Bounds.EnergyGlobal
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- A pure block pattern is exactly an equivalence relation on the rows, with
-- the value 3 inside a class (off diagonal) and -1 between classes.
def nearRelation23 (A : ZMatrix 23) (i j : Fin 23) : Prop :=
  i = j ∨ gram A i j = 3

theorem gram_symmetry23 (A : ZMatrix 23) (i j : Fin 23) : gram A i j = gram A j i := by
  rw [gram_apply, gram_apply]
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm _ _

theorem nonTemplate23_dichotomy (A : ZMatrix 23) :
    (∃ i j : Fin 23, i ≠ j ∧ gram A i j ≠ -1 ∧ gram A i j ≠ 3) ∨
    (∃ i j k : Fin 23, nearRelation23 A i j ∧ nearRelation23 A j k ∧ ¬ nearRelation23 A i k) ∨
    Equivalence (nearRelation23 A) := by
  by_cases hbad : ∃ i j : Fin 23, i ≠ j ∧ gram A i j ≠ -1 ∧ gram A i j ≠ 3
  · exact Or.inl hbad
  right
  by_cases hpath : ∃ i j k : Fin 23, nearRelation23 A i j ∧ nearRelation23 A j k ∧ ¬ nearRelation23 A i k
  · exact Or.inl hpath
  right
  refine ⟨fun i => Or.inl rfl, ?_, ?_⟩
  · intro i j hij
    rcases hij with he | he
    · exact Or.inl he.symm
    · exact Or.inr ((gram_symmetry23 A j i).trans he)
  · intro i j k hij hjk
    by_contra h
    exact hpath ⟨i,j,k,hij,hjk,h⟩

-- A non-template correlation, under parity normalization, has magnitude >=5.
theorem outsideTemplate_energy (x : ℤ) (hm : x % 4 = 3) (h1 : x ≠ -1) (h3 : x ≠ 3) :
    25 ≤ x^2 := by
  have hx : x ≤ -5 ∨ 7 ≤ x := by omega
  rcases hx with h | h
  · have ht := mul_nonneg (show 0 ≤ -x-5 by omega) (show 0 ≤ -x+5 by omega)
    nlinarith only [ht]
  · have ht := mul_nonneg (show 0 ≤ x-5 by omega) (show 0 ≤ x+5 by omega)
    nlinarith only [ht]

-- Uniform polynomial bound for any measured residual budget, so later
-- branch-and-bound certificates can use different energy thresholds.
theorem order23_energy_budget_polynomial {A : ZMatrix 23} (hA : IsSign A)
    (t : ℕ) (hc : (∑ i, gram (projectedTail A) i i) ≤ (t : ℤ)) :
    (22 : ℕ)^22 * 23^46 * (score A * score A) ≤ 23^3 * t^22 := by
  have ht := residual_trace_budget (n := 22) (by decide) A (t : ℤ) hc
  have hi : (22 : ℤ)^22 * (gram (projectedTail A)).det ≤ (t : ℤ)^22 := by exact_mod_cast ht
  have hs := projected_gram_split hA
  rw [gram_det, projected_det] at hs
  change (23 : ℤ)^23 * A.det * ((23 : ℤ)^23 * A.det) =
    (23 : ℤ)^3 * (gram (projectedTail A)).det at hs
  have he : (22 : ℤ)^22 * (23 : ℤ)^46 * (A.det*A.det) ≤ (23 : ℤ)^3 * (t : ℤ)^22 := by
    calc
      _ = (22 : ℤ)^22 * ((23 : ℤ)^23*A.det * ((23 : ℤ)^23*A.det)) := by ring
      _ = (22 : ℤ)^22 * ((23 : ℤ)^3*(gram (projectedTail A)).det) := by rw [hs]
      _ = (23 : ℤ)^3 * ((22 : ℤ)^22*(gram (projectedTail A)).det) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hi (by norm_num)
  have ha : ((score A * score A : ℕ) : ℤ) = A.det*A.det := by
    simpa only [score, Int.natAbs_mul] using Int.natAbs_of_nonneg (mul_self_nonneg A.det)
  rw [← ha] at he
  exact_mod_cast he

theorem order23_record_energy_first {A : ZMatrix 23} (hA : IsSign A)
    (hc : 518 ≤ ∑ i : Fin 22, (projectionCoeff A i.succ)^2) :
    score A ≤ 2^22*662671875 := by
  have htrace : (∑ i, gram (projectedTail A) i i) ≤ 255760 := by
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
  have h := order23_energy_budget_polynomial hA 255760 htrace
  rw [score_factor_two hA] at h ⊢
  by_contra hn
  have hk : 662671876 ≤ score (differenceCore (n := 22) A) := by omega
  have hm := Nat.mul_le_mul_left (2^22) hk
  have hmul := Nat.mul_le_mul_left (22^22*23^46) (Nat.mul_le_mul hm hm)
  have hbad : (23 : ℕ)^3*255760^22 < 22^22*23^46*((2^22*662671876)*(2^22*662671876)) := by decide +kernel
  exact (not_lt_of_ge (le_trans hmul h)) hbad

theorem order23_record_energy_any {A : ZMatrix 23} (hA : IsSign A)
    (j : Fin 23) (hc : 1047 ≤ columnEnergy23 A j) : score A ≤ 2^22*662671875 := by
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
  have hh : 518 ≤ ∑ i : Fin 22, (projectionCoeff B i.succ)^2 := by omega
  have hb := order23_record_energy_first hB hh
  have hd : B.det = A.det := Matrix.det_submatrix_equiv_self e A
  simpa only [score, hd] using hb

-- Every matrix exceeding the record has bounded correlation energy in every column.
theorem order23_above_record_energy_cap {A : ZMatrix 23} (hA : IsSign A)
    (hlarge : 2^22*662671875 < score A) (j : Fin 23) : columnEnergy23 A j ≤ 1046 := by
  by_contra hn
  exact (not_lt_of_ge (order23_record_energy_any hA j (by omega))) hlarge

-- At odd order every Gram entry is odd, so each square is 1 modulo 8.
theorem oddSquare23_mod_eight (x : ℤ) (hx : x % 2 = 1) : x^2 % 8 = 1 := by
  have hr : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
  rw [pow_two, Int.mul_emod x x 8]
  rcases hr with h | h | h | h <;> norm_num [h]

theorem columnEnergy23_mod_eight {A : ZMatrix 23} (hA : IsSign A) (j : Fin 23) :
    columnEnergy23 A j % 8 = 7 := by
  have hm (i : Fin 23) : (gram A i j)^2 % 8 = 1 := by
    apply oddSquare23_mod_eight
    have hd := dot_count (hA i) (hA j)
    change gram A i j = (Fintype.card (Fin 23) : ℤ) - 2 * negCount (A i) - 2 * negCount (A j) + 4 * overlap (A i) (A j) at hd
    norm_num at hd
    omega
  have ht (i : Fin 23) : (gram A i j)^2 = 8*((gram A i j)^2/8)+1 := by
    have h := hm i
    omega
  have he : columnEnergy23 A j = 8*(∑ i : Fin 23, (gram A i j)^2/8)+23 := by
    unfold columnEnergy23
    calc
      _ = ∑ i : Fin 23, (8*((gram A i j)^2/8)+1) := Finset.sum_congr rfl (fun i _ => ht i)
      _ = _ := by simp [Finset.sum_add_distrib, ← Finset.mul_sum]
  omega

theorem order23_above_record_energy_cap_mod {A : ZMatrix 23} (hA : IsSign A)
    (hlarge : 2^22*662671875 < score A) (j : Fin 23) : columnEnergy23 A j ≤ 1039 := by
  have h := order23_above_record_energy_cap hA hlarge j
  have hm := columnEnergy23_mod_eight hA j
  omega

end Hadamard
