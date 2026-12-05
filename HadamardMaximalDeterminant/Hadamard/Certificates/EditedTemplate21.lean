module

public import Hadamard.Bounds.GroupedInverse
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- R16 representative 21: [1, 1, 1, 1, 1, 5, 6, 7], edited block pair [0, 6].
def editedLabel21 : Fin 23 → Fin 9 := ![0, 2, 3, 4, 5, 6, 6, 6, 6, 6, 1, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8]
def editedCoeff21 : ZMatrix 9 := !![405, -4050, -1800, -1800, -1800, -1800, -1080, -675, -900; -4050, 180, -1200, -1200, -1200, -1200, -720, 990, -600; -1800, -1200, 1280, -1600, -1600, -1600, -960, -840, -800; -1800, -1200, -1600, 1280, -1600, -1600, -960, -840, -800; -1800, -1200, -1600, -1600, 1280, -1600, -960, -840, -800; -1800, -1200, -1600, -1600, -1600, 1280, -960, -840, -800; -1080, -720, -960, -960, -960, -960, 1152, -504, -480; -675, 990, -840, -840, -840, -840, -504, 1125, -420; -900, -600, -800, -800, -800, -800, -480, -420, 1040]
def editedBlock21 : ZMatrix 9 := !![3, -5, -1, -1, -1, -1, -1, -1, -1; -5, 3, -1, -1, -1, -1, -1, 3, -1; -1, -1, 3, -1, -1, -1, -1, -1, -1; -1, -1, -1, 3, -1, -1, -1, -1, -1; -1, -1, -1, -1, 3, -1, -1, -1, -1; -1, -1, -1, -1, -1, 3, -1, -1, -1; -1, -1, -1, -1, -1, -1, 3, -1, -1; -1, 3, -1, -1, -1, -1, -1, 3, -1; -1, -1, -1, -1, -1, -1, -1, -1, 3]
def editedGram21 : ZMatrix 23 := Matrix.of fun i j =>
  if i = j then 23 else editedBlock21 (editedLabel21 i) (editedLabel21 j)

def editedPoly21 (s : Fin 9 → ℤ) : ℤ := (405) * s 0 * s 0 + (-8100) * s 0 * s 1 + (-3600) * s 0 * s 2 + (-3600) * s 0 * s 3 + (-3600) * s 0 * s 4 + (-3600) * s 0 * s 5 + (-2160) * s 0 * s 6 + (-1350) * s 0 * s 7 + (-1800) * s 0 * s 8 + (180) * s 1 * s 1 + (-2400) * s 1 * s 2 + (-2400) * s 1 * s 3 + (-2400) * s 1 * s 4 + (-2400) * s 1 * s 5 + (-1440) * s 1 * s 6 + (1980) * s 1 * s 7 + (-1200) * s 1 * s 8 + (1280) * s 2 * s 2 + (-3200) * s 2 * s 3 + (-3200) * s 2 * s 4 + (-3200) * s 2 * s 5 + (-1920) * s 2 * s 6 + (-1680) * s 2 * s 7 + (-1600) * s 2 * s 8 + (1280) * s 3 * s 3 + (-3200) * s 3 * s 4 + (-3200) * s 3 * s 5 + (-1920) * s 3 * s 6 + (-1680) * s 3 * s 7 + (-1600) * s 3 * s 8 + (1280) * s 4 * s 4 + (-3200) * s 4 * s 5 + (-1920) * s 4 * s 6 + (-1680) * s 4 * s 7 + (-1600) * s 4 * s 8 + (1280) * s 5 * s 5 + (-1920) * s 5 * s 6 + (-1680) * s 5 * s 7 + (-1600) * s 5 * s 8 + (1152) * s 6 * s 6 + (-1008) * s 6 * s 7 + (-960) * s 6 * s 8 + (1125) * s 7 * s 7 + (-840) * s 7 * s 8 + (1040) * s 8 * s 8

theorem editedQuad21_expansion (s : Fin 9 → ℤ) : groupedQuad editedCoeff21 s = editedPoly21 s := by
  simp only [groupedQuad, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (((405) * s 0 * s 0 + ((-4050) * s 0 * s 1 + ((-1800) * s 0 * s 2 + ((-1800) * s 0 * s 3 + ((-1800) * s 0 * s 4 + ((-1800) * s 0 * s 5 + ((-1080) * s 0 * s 6 + ((-675) * s 0 * s 7 + ((-900) * s 0 * s 8 + 0))))))))) + (((-4050) * s 1 * s 0 + ((180) * s 1 * s 1 + ((-1200) * s 1 * s 2 + ((-1200) * s 1 * s 3 + ((-1200) * s 1 * s 4 + ((-1200) * s 1 * s 5 + ((-720) * s 1 * s 6 + ((990) * s 1 * s 7 + ((-600) * s 1 * s 8 + 0))))))))) + (((-1800) * s 2 * s 0 + ((-1200) * s 2 * s 1 + ((1280) * s 2 * s 2 + ((-1600) * s 2 * s 3 + ((-1600) * s 2 * s 4 + ((-1600) * s 2 * s 5 + ((-960) * s 2 * s 6 + ((-840) * s 2 * s 7 + ((-800) * s 2 * s 8 + 0))))))))) + (((-1800) * s 3 * s 0 + ((-1200) * s 3 * s 1 + ((-1600) * s 3 * s 2 + ((1280) * s 3 * s 3 + ((-1600) * s 3 * s 4 + ((-1600) * s 3 * s 5 + ((-960) * s 3 * s 6 + ((-840) * s 3 * s 7 + ((-800) * s 3 * s 8 + 0))))))))) + (((-1800) * s 4 * s 0 + ((-1200) * s 4 * s 1 + ((-1600) * s 4 * s 2 + ((-1600) * s 4 * s 3 + ((1280) * s 4 * s 4 + ((-1600) * s 4 * s 5 + ((-960) * s 4 * s 6 + ((-840) * s 4 * s 7 + ((-800) * s 4 * s 8 + 0))))))))) + (((-1800) * s 5 * s 0 + ((-1200) * s 5 * s 1 + ((-1600) * s 5 * s 2 + ((-1600) * s 5 * s 3 + ((-1600) * s 5 * s 4 + ((1280) * s 5 * s 5 + ((-960) * s 5 * s 6 + ((-840) * s 5 * s 7 + ((-800) * s 5 * s 8 + 0))))))))) + (((-1080) * s 6 * s 0 + ((-720) * s 6 * s 1 + ((-960) * s 6 * s 2 + ((-960) * s 6 * s 3 + ((-960) * s 6 * s 4 + ((-960) * s 6 * s 5 + ((1152) * s 6 * s 6 + ((-504) * s 6 * s 7 + ((-480) * s 6 * s 8 + 0))))))))) + (((-675) * s 7 * s 0 + ((990) * s 7 * s 1 + ((-840) * s 7 * s 2 + ((-840) * s 7 * s 3 + ((-840) * s 7 * s 4 + ((-840) * s 7 * s 5 + ((-504) * s 7 * s 6 + ((1125) * s 7 * s 7 + ((-420) * s 7 * s 8 + 0))))))))) + (((-900) * s 8 * s 0 + ((-600) * s 8 * s 1 + ((-800) * s 8 * s 2 + ((-800) * s 8 * s 3 + ((-800) * s 8 * s 4 + ((-800) * s 8 * s 5 + ((-480) * s 8 * s 6 + ((-420) * s 8 * s 7 + ((1040) * s 8 * s 8 + 0))))))))) + 0))))))))) = editedPoly21 s
  unfold editedPoly21
  ring

def editedS21 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 2) (x4 : Fin 2) (x5 : Fin 2) (x6 : Fin 6) (x7 : Fin 6) (x8 : Fin 8) : Fin 9 → ℤ := ![2*(x0.val : ℤ)-1, 2*(x1.val : ℤ)-1, 2*(x2.val : ℤ)-1, 2*(x3.val : ℤ)-1, 2*(x4.val : ℤ)-1, 2*(x5.val : ℤ)-1, 2*(x6.val : ℤ)-5, 2*(x7.val : ℤ)-5, 2*(x8.val : ℤ)-7]
def editedProfile21 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 2) (x4 : Fin 2) (x5 : Fin 2) (x6 : Fin 6) (x7 : Fin 6) (x8 : Fin 8) : Prop := editedPoly21 (editedS21 x0 x1 x2 x3 x4 x5 x6 x7 x8) = 51840

set_option maxRecDepth 8192 in
set_option maxHeartbeats 60000000 in
theorem editedProfile21_modular (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) : ∀ (x3 : Fin 2) (x4 : Fin 2) (x5 : Fin 2) (x6 : Fin 6) (x7 : Fin 6) (x8 : Fin 8),
    editedProfile21 x0 x1 x2 x3 x4 x5 x6 x7 x8 → ((1) * ((editedS21 x0 x1 x2 x3 x4 x5 x6 x7 x8) 0 * (editedS21 x0 x1 x2 x3 x4 x5 x6 x7 x8) 0) + (2) * ((editedS21 x0 x1 x2 x3 x4 x5 x6 x7 x8) 0 * (editedS21 x0 x1 x2 x3 x4 x5 x6 x7 x8) 1) + (2) * ((editedS21 x0 x1 x2 x3 x4 x5 x6 x7 x8) 0 * (editedS21 x0 x1 x2 x3 x4 x5 x6 x7 x8) 2) + (1) * ((editedS21 x0 x1 x2 x3 x4 x5 x6 x7 x8) 1 * (editedS21 x0 x1 x2 x3 x4 x5 x6 x7 x8) 2)) % 3 = 0 := by
  unfold editedProfile21
  fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem editedInverse21 : editedGram21 * groupedInverse editedLabel21 editedCoeff21 17280 =
    (345600 : ℤ) • (1 : ZMatrix 23) := by
  have h : ∀ i j : Fin 23, (editedGram21 * groupedInverse editedLabel21 editedCoeff21 17280) i j =
      ((345600 : ℤ) • (1 : ZMatrix 23)) i j := by
    intro i
    fin_cases i <;> decide +kernel
  ext i j
  exact h i j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem no_editedGram21 {A : ZMatrix 23} (hA : IsSign A) (hd : A.det ≠ 0)
    (hG : gram A = editedGram21) : False := by
  have h0 (j : Fin 23) := label_sum_domain (k := 1) editedLabel21 0 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h1 (j : Fin 23) := label_sum_domain (k := 1) editedLabel21 1 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h2 (j : Fin 23) := label_sum_domain (k := 1) editedLabel21 2 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h3 (j : Fin 23) := label_sum_domain (k := 1) editedLabel21 3 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h4 (j : Fin 23) := label_sum_domain (k := 1) editedLabel21 4 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h5 (j : Fin 23) := label_sum_domain (k := 1) editedLabel21 5 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h6 (j : Fin 23) := label_sum_domain (k := 5) editedLabel21 6 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h7 (j : Fin 23) := label_sum_domain (k := 5) editedLabel21 7 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h8 (j : Fin 23) := label_sum_domain (k := 7) editedLabel21 8 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  let x0 : Fin 23 → Fin 2 := fun j => Classical.choose (h0 j)
  let x1 : Fin 23 → Fin 2 := fun j => Classical.choose (h1 j)
  let x2 : Fin 23 → Fin 2 := fun j => Classical.choose (h2 j)
  let x3 : Fin 23 → Fin 2 := fun j => Classical.choose (h3 j)
  let x4 : Fin 23 → Fin 2 := fun j => Classical.choose (h4 j)
  let x5 : Fin 23 → Fin 2 := fun j => Classical.choose (h5 j)
  let x6 : Fin 23 → Fin 6 := fun j => Classical.choose (h6 j)
  let x7 : Fin 23 → Fin 6 := fun j => Classical.choose (h7 j)
  let x8 : Fin 23 → Fin 8 := fun j => Classical.choose (h8 j)
  have hx0 (j : Fin 23) : labelSum editedLabel21 (fun i => A i j) 0 = 2*((x0 j).val : ℤ)-1 := Classical.choose_spec (h0 j)
  have hx1 (j : Fin 23) : labelSum editedLabel21 (fun i => A i j) 1 = 2*((x1 j).val : ℤ)-1 := Classical.choose_spec (h1 j)
  have hx2 (j : Fin 23) : labelSum editedLabel21 (fun i => A i j) 2 = 2*((x2 j).val : ℤ)-1 := Classical.choose_spec (h2 j)
  have hx3 (j : Fin 23) : labelSum editedLabel21 (fun i => A i j) 3 = 2*((x3 j).val : ℤ)-1 := Classical.choose_spec (h3 j)
  have hx4 (j : Fin 23) : labelSum editedLabel21 (fun i => A i j) 4 = 2*((x4 j).val : ℤ)-1 := Classical.choose_spec (h4 j)
  have hx5 (j : Fin 23) : labelSum editedLabel21 (fun i => A i j) 5 = 2*((x5 j).val : ℤ)-1 := Classical.choose_spec (h5 j)
  have hx6 (j : Fin 23) : labelSum editedLabel21 (fun i => A i j) 6 = 2*((x6 j).val : ℤ)-5 := Classical.choose_spec (h6 j)
  have hx7 (j : Fin 23) : labelSum editedLabel21 (fun i => A i j) 7 = 2*((x7 j).val : ℤ)-5 := Classical.choose_spec (h7 j)
  have hx8 (j : Fin 23) : labelSum editedLabel21 (fun i => A i j) 8 = 2*((x8 j).val : ℤ)-7 := Classical.choose_spec (h8 j)
  have hp (j : Fin 23) : editedProfile21 (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (x7 j) (x8 j) := by
    have he := grouped_profile_equation A editedLabel21 editedCoeff21 17280 hA hd (by rw [hG]; exact editedInverse21) j
    rw [editedQuad21_expansion] at he
    unfold editedPoly21 at he
    rw [hx0 j, hx1 j, hx2 j, hx3 j, hx4 j, hx5 j, hx6 j, hx7 j, hx8 j] at he
    exact he
  have hm0 := label_sum_moment A editedLabel21 0 0
  rw [hG] at hm0
  have hv0 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel21 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel21 k = 0), editedGram21 i k) = (23 : ℤ) := by decide +kernel
  rw [hv0] at hm0
  have hm1 := label_sum_moment A editedLabel21 0 1
  rw [hG] at hm1
  have hv1 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel21 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel21 k = 1), editedGram21 i k) = (-5 : ℤ) := by decide +kernel
  rw [hv1] at hm1
  have hm2 := label_sum_moment A editedLabel21 0 2
  rw [hG] at hm2
  have hv2 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel21 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel21 k = 2), editedGram21 i k) = (-1 : ℤ) := by decide +kernel
  rw [hv2] at hm2
  have hm3 := label_sum_moment A editedLabel21 1 2
  rw [hG] at hm3
  have hv3 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel21 i = 1),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel21 k = 2), editedGram21 i k) = (-1 : ℤ) := by decide +kernel
  rw [hv3] at hm3
  let f : Fin 23 → Fin 4 → ℤ := fun j => ![labelSum editedLabel21 (fun i => A i j) 0 * labelSum editedLabel21 (fun i => A i j) 0, labelSum editedLabel21 (fun i => A i j) 0 * labelSum editedLabel21 (fun i => A i j) 1, labelSum editedLabel21 (fun i => A i j) 0 * labelSum editedLabel21 (fun i => A i j) 2, labelSum editedLabel21 (fun i => A i j) 1 * labelSum editedLabel21 (fun i => A i j) 2]
  have hm : ∀ i : Fin 4, (∑ j, f j i) = (![23, -5, -1, -1] : Fin 4 → ℤ) i := by
    intro i
    fin_cases i
    · exact hm0
    · exact hm1
    · exact hm2
    · exact hm3
  apply modular_moment_obstruction (![1, 2, 2, 1] : Fin 4 → ℤ) (![23, -5, -1, -1] : Fin 4 → ℤ) f hm
  · intro j
    have h := editedProfile21_modular (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (x7 j) (x8 j) (hp j)
    have hs : (∑ i : Fin 4, (![1, 2, 2, 1] : Fin 4 → ℤ) i * f j i) =
        (1) * (labelSum editedLabel21 (fun i => A i j) 0 * labelSum editedLabel21 (fun i => A i j) 0) + (2) * (labelSum editedLabel21 (fun i => A i j) 0 * labelSum editedLabel21 (fun i => A i j) 1) + (2) * (labelSum editedLabel21 (fun i => A i j) 0 * labelSum editedLabel21 (fun i => A i j) 2) + (1) * (labelSum editedLabel21 (fun i => A i j) 1 * labelSum editedLabel21 (fun i => A i j) 2) := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
      change ((1) * (labelSum editedLabel21 (fun i => A i j) 0 * labelSum editedLabel21 (fun i => A i j) 0) + ((2) * (labelSum editedLabel21 (fun i => A i j) 0 * labelSum editedLabel21 (fun i => A i j) 1) + ((2) * (labelSum editedLabel21 (fun i => A i j) 0 * labelSum editedLabel21 (fun i => A i j) 2) + ((1) * (labelSum editedLabel21 (fun i => A i j) 1 * labelSum editedLabel21 (fun i => A i j) 2) + 0)))) = _
      ring
    rw [hs, hx0 j, hx1 j, hx2 j]
    exact h
  · norm_num [Fin.sum_univ_succ]

end Hadamard
