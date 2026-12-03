module

public import Hadamard.Bounds.GroupedInverse
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- R16 representative 15: [1, 2, 5, 5, 5, 5], edited block pair [1, 1].
def editedLabel15 : Fin 23 → Fin 7 := ![2, 0, 1, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6]
def editedCoeff15 : ZMatrix 7 := !![20, -25, -25, -15, -15, -15, -15; -25, 20, -25, -15, -15, -15, -15; -25, -25, 20, -15, -15, -15, -15; -15, -15, -15, 18, -9, -9, -9; -15, -15, -15, -9, 18, -9, -9; -15, -15, -15, -9, -9, 18, -9; -15, -15, -15, -9, -9, -9, 18]
def editedBlock15 : ZMatrix 7 := !![3, -1, -1, -1, -1, -1, -1; -1, 3, -1, -1, -1, -1, -1; -1, -1, 3, -1, -1, -1, -1; -1, -1, -1, 3, -1, -1, -1; -1, -1, -1, -1, 3, -1, -1; -1, -1, -1, -1, -1, 3, -1; -1, -1, -1, -1, -1, -1, 3]
def editedGram15 : ZMatrix 23 := Matrix.of fun i j =>
  if i = j then 23 else editedBlock15 (editedLabel15 i) (editedLabel15 j)

def editedPoly15 (s : Fin 7 → ℤ) : ℤ := (20) * s 0 * s 0 + (-50) * s 0 * s 1 + (-50) * s 0 * s 2 + (-30) * s 0 * s 3 + (-30) * s 0 * s 4 + (-30) * s 0 * s 5 + (-30) * s 0 * s 6 + (20) * s 1 * s 1 + (-50) * s 1 * s 2 + (-30) * s 1 * s 3 + (-30) * s 1 * s 4 + (-30) * s 1 * s 5 + (-30) * s 1 * s 6 + (20) * s 2 * s 2 + (-30) * s 2 * s 3 + (-30) * s 2 * s 4 + (-30) * s 2 * s 5 + (-30) * s 2 * s 6 + (18) * s 3 * s 3 + (-18) * s 3 * s 4 + (-18) * s 3 * s 5 + (-18) * s 3 * s 6 + (18) * s 4 * s 4 + (-18) * s 4 * s 5 + (-18) * s 4 * s 6 + (18) * s 5 * s 5 + (-18) * s 5 * s 6 + (18) * s 6 * s 6

theorem editedQuad15_expansion (s : Fin 7 → ℤ) : groupedQuad editedCoeff15 s = editedPoly15 s := by
  simp only [groupedQuad, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (((20) * s 0 * s 0 + ((-25) * s 0 * s 1 + ((-25) * s 0 * s 2 + ((-15) * s 0 * s 3 + ((-15) * s 0 * s 4 + ((-15) * s 0 * s 5 + ((-15) * s 0 * s 6 + 0))))))) + (((-25) * s 1 * s 0 + ((20) * s 1 * s 1 + ((-25) * s 1 * s 2 + ((-15) * s 1 * s 3 + ((-15) * s 1 * s 4 + ((-15) * s 1 * s 5 + ((-15) * s 1 * s 6 + 0))))))) + (((-25) * s 2 * s 0 + ((-25) * s 2 * s 1 + ((20) * s 2 * s 2 + ((-15) * s 2 * s 3 + ((-15) * s 2 * s 4 + ((-15) * s 2 * s 5 + ((-15) * s 2 * s 6 + 0))))))) + (((-15) * s 3 * s 0 + ((-15) * s 3 * s 1 + ((-15) * s 3 * s 2 + ((18) * s 3 * s 3 + ((-9) * s 3 * s 4 + ((-9) * s 3 * s 5 + ((-9) * s 3 * s 6 + 0))))))) + (((-15) * s 4 * s 0 + ((-15) * s 4 * s 1 + ((-15) * s 4 * s 2 + ((-9) * s 4 * s 3 + ((18) * s 4 * s 4 + ((-9) * s 4 * s 5 + ((-9) * s 4 * s 6 + 0))))))) + (((-15) * s 5 * s 0 + ((-15) * s 5 * s 1 + ((-15) * s 5 * s 2 + ((-9) * s 5 * s 3 + ((-9) * s 5 * s 4 + ((18) * s 5 * s 5 + ((-9) * s 5 * s 6 + 0))))))) + (((-15) * s 6 * s 0 + ((-15) * s 6 * s 1 + ((-15) * s 6 * s 2 + ((-9) * s 6 * s 3 + ((-9) * s 6 * s 4 + ((-9) * s 6 * s 5 + ((18) * s 6 * s 6 + 0))))))) + 0))))))) = editedPoly15 s
  unfold editedPoly15
  ring

def editedS15 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 6) (x4 : Fin 6) (x5 : Fin 6) (x6 : Fin 6) : Fin 7 → ℤ := ![2*(x0.val : ℤ)-1, 2*(x1.val : ℤ)-1, 2*(x2.val : ℤ)-1, 2*(x3.val : ℤ)-5, 2*(x4.val : ℤ)-5, 2*(x5.val : ℤ)-5, 2*(x6.val : ℤ)-5]
def editedProfile15 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 6) (x4 : Fin 6) (x5 : Fin 6) (x6 : Fin 6) : Prop := editedPoly15 (editedS15 x0 x1 x2 x3 x4 x5 x6) = 810

set_option maxRecDepth 8192 in
set_option maxHeartbeats 60000000 in
theorem editedProfile15_modular (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) : ∀ (x3 : Fin 6) (x4 : Fin 6) (x5 : Fin 6) (x6 : Fin 6),
    editedProfile15 x0 x1 x2 x3 x4 x5 x6 → ((2) * ((editedS15 x0 x1 x2 x3 x4 x5 x6) 0 * (editedS15 x0 x1 x2 x3 x4 x5 x6) 0) + (1) * ((editedS15 x0 x1 x2 x3 x4 x5 x6) 0 * (editedS15 x0 x1 x2 x3 x4 x5 x6) 3) + (1) * ((editedS15 x0 x1 x2 x3 x4 x5 x6) 0 * (editedS15 x0 x1 x2 x3 x4 x5 x6) 4) + (1) * ((editedS15 x0 x1 x2 x3 x4 x5 x6) 0 * (editedS15 x0 x1 x2 x3 x4 x5 x6) 5) + (1) * ((editedS15 x0 x1 x2 x3 x4 x5 x6) 0 * (editedS15 x0 x1 x2 x3 x4 x5 x6) 6)) % 3 = 0 := by
  unfold editedProfile15
  fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem editedInverse15 : editedGram15 * groupedInverse editedLabel15 editedCoeff15 270 =
    (5400 : ℤ) • (1 : ZMatrix 23) := by
  have h : ∀ i j : Fin 23, (editedGram15 * groupedInverse editedLabel15 editedCoeff15 270) i j =
      ((5400 : ℤ) • (1 : ZMatrix 23)) i j := by
    intro i
    fin_cases i <;> decide +kernel
  ext i j
  exact h i j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem no_editedGram15 {A : ZMatrix 23} (hA : IsSign A) (hd : A.det ≠ 0)
    (hG : gram A = editedGram15) : False := by
  have h0 (j : Fin 23) := label_sum_domain (k := 1) editedLabel15 0 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h1 (j : Fin 23) := label_sum_domain (k := 1) editedLabel15 1 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h2 (j : Fin 23) := label_sum_domain (k := 1) editedLabel15 2 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h3 (j : Fin 23) := label_sum_domain (k := 5) editedLabel15 3 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h4 (j : Fin 23) := label_sum_domain (k := 5) editedLabel15 4 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h5 (j : Fin 23) := label_sum_domain (k := 5) editedLabel15 5 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h6 (j : Fin 23) := label_sum_domain (k := 5) editedLabel15 6 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  let x0 : Fin 23 → Fin 2 := fun j => Classical.choose (h0 j)
  let x1 : Fin 23 → Fin 2 := fun j => Classical.choose (h1 j)
  let x2 : Fin 23 → Fin 2 := fun j => Classical.choose (h2 j)
  let x3 : Fin 23 → Fin 6 := fun j => Classical.choose (h3 j)
  let x4 : Fin 23 → Fin 6 := fun j => Classical.choose (h4 j)
  let x5 : Fin 23 → Fin 6 := fun j => Classical.choose (h5 j)
  let x6 : Fin 23 → Fin 6 := fun j => Classical.choose (h6 j)
  have hx0 (j : Fin 23) : labelSum editedLabel15 (fun i => A i j) 0 = 2*((x0 j).val : ℤ)-1 := Classical.choose_spec (h0 j)
  have hx1 (j : Fin 23) : labelSum editedLabel15 (fun i => A i j) 1 = 2*((x1 j).val : ℤ)-1 := Classical.choose_spec (h1 j)
  have hx2 (j : Fin 23) : labelSum editedLabel15 (fun i => A i j) 2 = 2*((x2 j).val : ℤ)-1 := Classical.choose_spec (h2 j)
  have hx3 (j : Fin 23) : labelSum editedLabel15 (fun i => A i j) 3 = 2*((x3 j).val : ℤ)-5 := Classical.choose_spec (h3 j)
  have hx4 (j : Fin 23) : labelSum editedLabel15 (fun i => A i j) 4 = 2*((x4 j).val : ℤ)-5 := Classical.choose_spec (h4 j)
  have hx5 (j : Fin 23) : labelSum editedLabel15 (fun i => A i j) 5 = 2*((x5 j).val : ℤ)-5 := Classical.choose_spec (h5 j)
  have hx6 (j : Fin 23) : labelSum editedLabel15 (fun i => A i j) 6 = 2*((x6 j).val : ℤ)-5 := Classical.choose_spec (h6 j)
  have hp (j : Fin 23) : editedProfile15 (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) := by
    have he := grouped_profile_equation A editedLabel15 editedCoeff15 270 hA hd (by rw [hG]; exact editedInverse15) j
    rw [editedQuad15_expansion] at he
    unfold editedPoly15 at he
    rw [hx0 j, hx1 j, hx2 j, hx3 j, hx4 j, hx5 j, hx6 j] at he
    exact he
  have hm0 := label_sum_moment A editedLabel15 0 0
  rw [hG] at hm0
  have hv0 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel15 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel15 k = 0), editedGram15 i k) = (23 : ℤ) := by decide +kernel
  rw [hv0] at hm0
  have hm1 := label_sum_moment A editedLabel15 0 3
  rw [hG] at hm1
  have hv1 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel15 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel15 k = 3), editedGram15 i k) = (-5 : ℤ) := by decide +kernel
  rw [hv1] at hm1
  have hm2 := label_sum_moment A editedLabel15 0 4
  rw [hG] at hm2
  have hv2 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel15 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel15 k = 4), editedGram15 i k) = (-5 : ℤ) := by decide +kernel
  rw [hv2] at hm2
  have hm3 := label_sum_moment A editedLabel15 0 5
  rw [hG] at hm3
  have hv3 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel15 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel15 k = 5), editedGram15 i k) = (-5 : ℤ) := by decide +kernel
  rw [hv3] at hm3
  have hm4 := label_sum_moment A editedLabel15 0 6
  rw [hG] at hm4
  have hv4 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel15 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel15 k = 6), editedGram15 i k) = (-5 : ℤ) := by decide +kernel
  rw [hv4] at hm4
  let f : Fin 23 → Fin 5 → ℤ := fun j => ![labelSum editedLabel15 (fun i => A i j) 0 * labelSum editedLabel15 (fun i => A i j) 0, labelSum editedLabel15 (fun i => A i j) 0 * labelSum editedLabel15 (fun i => A i j) 3, labelSum editedLabel15 (fun i => A i j) 0 * labelSum editedLabel15 (fun i => A i j) 4, labelSum editedLabel15 (fun i => A i j) 0 * labelSum editedLabel15 (fun i => A i j) 5, labelSum editedLabel15 (fun i => A i j) 0 * labelSum editedLabel15 (fun i => A i j) 6]
  have hm : ∀ i : Fin 5, (∑ j, f j i) = (![23, -5, -5, -5, -5] : Fin 5 → ℤ) i := by
    intro i
    fin_cases i
    · exact hm0
    · exact hm1
    · exact hm2
    · exact hm3
    · exact hm4
  apply modular_moment_obstruction (![2, 1, 1, 1, 1] : Fin 5 → ℤ) (![23, -5, -5, -5, -5] : Fin 5 → ℤ) f hm
  · intro j
    have h := editedProfile15_modular (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (hp j)
    have hs : (∑ i : Fin 5, (![2, 1, 1, 1, 1] : Fin 5 → ℤ) i * f j i) =
        (2) * (labelSum editedLabel15 (fun i => A i j) 0 * labelSum editedLabel15 (fun i => A i j) 0) + (1) * (labelSum editedLabel15 (fun i => A i j) 0 * labelSum editedLabel15 (fun i => A i j) 3) + (1) * (labelSum editedLabel15 (fun i => A i j) 0 * labelSum editedLabel15 (fun i => A i j) 4) + (1) * (labelSum editedLabel15 (fun i => A i j) 0 * labelSum editedLabel15 (fun i => A i j) 5) + (1) * (labelSum editedLabel15 (fun i => A i j) 0 * labelSum editedLabel15 (fun i => A i j) 6) := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
      change ((2) * (labelSum editedLabel15 (fun i => A i j) 0 * labelSum editedLabel15 (fun i => A i j) 0) + ((1) * (labelSum editedLabel15 (fun i => A i j) 0 * labelSum editedLabel15 (fun i => A i j) 3) + ((1) * (labelSum editedLabel15 (fun i => A i j) 0 * labelSum editedLabel15 (fun i => A i j) 4) + ((1) * (labelSum editedLabel15 (fun i => A i j) 0 * labelSum editedLabel15 (fun i => A i j) 5) + ((1) * (labelSum editedLabel15 (fun i => A i j) 0 * labelSum editedLabel15 (fun i => A i j) 6) + 0))))) = _
      ring
    rw [hs, hx0 j, hx3 j, hx4 j, hx5 j, hx6 j]
    exact h
  · norm_num [Fin.sum_univ_succ]

end Hadamard
