module

public import Hadamard.Bounds.GroupedInverse
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- R16 representative 30: [1, 2, 2, 3, 5, 5, 5], edited block pair [1, 1].
def editedLabel30 : Fin 23 → Fin 8 := ![2, 0, 1, 3, 3, 4, 4, 4, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7]
def editedCoeff30 : ZMatrix 8 := !![425, -700, -700, -600, -525, -420, -420, -420; -700, 425, -700, -600, -525, -420, -420, -420; -700, -700, 425, -600, -525, -420, -420, -420; -600, -600, -600, 450, -450, -360, -360, -360; -525, -525, -525, -450, 450, -315, -315, -315; -420, -420, -420, -360, -315, 423, -252, -252; -420, -420, -420, -360, -315, -252, 423, -252; -420, -420, -420, -360, -315, -252, -252, 423]
def editedBlock30 : ZMatrix 8 := !![3, -1, -1, -1, -1, -1, -1, -1; -1, 3, -1, -1, -1, -1, -1, -1; -1, -1, 3, -1, -1, -1, -1, -1; -1, -1, -1, 3, -1, -1, -1, -1; -1, -1, -1, -1, 3, -1, -1, -1; -1, -1, -1, -1, -1, 3, -1, -1; -1, -1, -1, -1, -1, -1, 3, -1; -1, -1, -1, -1, -1, -1, -1, 3]
def editedGram30 : ZMatrix 23 := Matrix.of fun i j =>
  if i = j then 23 else editedBlock30 (editedLabel30 i) (editedLabel30 j)

def editedPoly30 (s : Fin 8 → ℤ) : ℤ := (425) * s 0 * s 0 + (-1400) * s 0 * s 1 + (-1400) * s 0 * s 2 + (-1200) * s 0 * s 3 + (-1050) * s 0 * s 4 + (-840) * s 0 * s 5 + (-840) * s 0 * s 6 + (-840) * s 0 * s 7 + (425) * s 1 * s 1 + (-1400) * s 1 * s 2 + (-1200) * s 1 * s 3 + (-1050) * s 1 * s 4 + (-840) * s 1 * s 5 + (-840) * s 1 * s 6 + (-840) * s 1 * s 7 + (425) * s 2 * s 2 + (-1200) * s 2 * s 3 + (-1050) * s 2 * s 4 + (-840) * s 2 * s 5 + (-840) * s 2 * s 6 + (-840) * s 2 * s 7 + (450) * s 3 * s 3 + (-900) * s 3 * s 4 + (-720) * s 3 * s 5 + (-720) * s 3 * s 6 + (-720) * s 3 * s 7 + (450) * s 4 * s 4 + (-630) * s 4 * s 5 + (-630) * s 4 * s 6 + (-630) * s 4 * s 7 + (423) * s 5 * s 5 + (-504) * s 5 * s 6 + (-504) * s 5 * s 7 + (423) * s 6 * s 6 + (-504) * s 6 * s 7 + (423) * s 7 * s 7

theorem editedQuad30_expansion (s : Fin 8 → ℤ) : groupedQuad editedCoeff30 s = editedPoly30 s := by
  simp only [groupedQuad, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (((425) * s 0 * s 0 + ((-700) * s 0 * s 1 + ((-700) * s 0 * s 2 + ((-600) * s 0 * s 3 + ((-525) * s 0 * s 4 + ((-420) * s 0 * s 5 + ((-420) * s 0 * s 6 + ((-420) * s 0 * s 7 + 0)))))))) + (((-700) * s 1 * s 0 + ((425) * s 1 * s 1 + ((-700) * s 1 * s 2 + ((-600) * s 1 * s 3 + ((-525) * s 1 * s 4 + ((-420) * s 1 * s 5 + ((-420) * s 1 * s 6 + ((-420) * s 1 * s 7 + 0)))))))) + (((-700) * s 2 * s 0 + ((-700) * s 2 * s 1 + ((425) * s 2 * s 2 + ((-600) * s 2 * s 3 + ((-525) * s 2 * s 4 + ((-420) * s 2 * s 5 + ((-420) * s 2 * s 6 + ((-420) * s 2 * s 7 + 0)))))))) + (((-600) * s 3 * s 0 + ((-600) * s 3 * s 1 + ((-600) * s 3 * s 2 + ((450) * s 3 * s 3 + ((-450) * s 3 * s 4 + ((-360) * s 3 * s 5 + ((-360) * s 3 * s 6 + ((-360) * s 3 * s 7 + 0)))))))) + (((-525) * s 4 * s 0 + ((-525) * s 4 * s 1 + ((-525) * s 4 * s 2 + ((-450) * s 4 * s 3 + ((450) * s 4 * s 4 + ((-315) * s 4 * s 5 + ((-315) * s 4 * s 6 + ((-315) * s 4 * s 7 + 0)))))))) + (((-420) * s 5 * s 0 + ((-420) * s 5 * s 1 + ((-420) * s 5 * s 2 + ((-360) * s 5 * s 3 + ((-315) * s 5 * s 4 + ((423) * s 5 * s 5 + ((-252) * s 5 * s 6 + ((-252) * s 5 * s 7 + 0)))))))) + (((-420) * s 6 * s 0 + ((-420) * s 6 * s 1 + ((-420) * s 6 * s 2 + ((-360) * s 6 * s 3 + ((-315) * s 6 * s 4 + ((-252) * s 6 * s 5 + ((423) * s 6 * s 6 + ((-252) * s 6 * s 7 + 0)))))))) + (((-420) * s 7 * s 0 + ((-420) * s 7 * s 1 + ((-420) * s 7 * s 2 + ((-360) * s 7 * s 3 + ((-315) * s 7 * s 4 + ((-252) * s 7 * s 5 + ((-252) * s 7 * s 6 + ((423) * s 7 * s 7 + 0)))))))) + 0)))))))) = editedPoly30 s
  unfold editedPoly30
  ring

def editedS30 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 3) (x4 : Fin 4) (x5 : Fin 6) (x6 : Fin 6) (x7 : Fin 6) : Fin 8 → ℤ := ![2*(x0.val : ℤ)-1, 2*(x1.val : ℤ)-1, 2*(x2.val : ℤ)-1, 2*(x3.val : ℤ)-2, 2*(x4.val : ℤ)-3, 2*(x5.val : ℤ)-5, 2*(x6.val : ℤ)-5, 2*(x7.val : ℤ)-5]
def editedProfile30 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 3) (x4 : Fin 4) (x5 : Fin 6) (x6 : Fin 6) (x7 : Fin 6) : Prop := editedPoly30 (editedS30 x0 x1 x2 x3 x4 x5 x6 x7) = 20250

set_option maxRecDepth 8192 in
set_option maxHeartbeats 60000000 in
theorem editedProfile30_modular (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) : ∀ (x3 : Fin 3) (x4 : Fin 4) (x5 : Fin 6) (x6 : Fin 6) (x7 : Fin 6),
    editedProfile30 x0 x1 x2 x3 x4 x5 x6 x7 → ((2) * ((editedS30 x0 x1 x2 x3 x4 x5 x6 x7) 0 * (editedS30 x0 x1 x2 x3 x4 x5 x6 x7) 0) + (1) * ((editedS30 x0 x1 x2 x3 x4 x5 x6 x7) 0 * (editedS30 x0 x1 x2 x3 x4 x5 x6 x7) 3) + (2) * ((editedS30 x0 x1 x2 x3 x4 x5 x6 x7) 0 * (editedS30 x0 x1 x2 x3 x4 x5 x6 x7) 4) + (1) * ((editedS30 x0 x1 x2 x3 x4 x5 x6 x7) 0 * (editedS30 x0 x1 x2 x3 x4 x5 x6 x7) 5) + (1) * ((editedS30 x0 x1 x2 x3 x4 x5 x6 x7) 0 * (editedS30 x0 x1 x2 x3 x4 x5 x6 x7) 6) + (1) * ((editedS30 x0 x1 x2 x3 x4 x5 x6 x7) 0 * (editedS30 x0 x1 x2 x3 x4 x5 x6 x7) 7)) % 3 = 0 := by
  unfold editedProfile30
  fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem editedInverse30 : editedGram30 * groupedInverse editedLabel30 editedCoeff30 6750 =
    (135000 : ℤ) • (1 : ZMatrix 23) := by
  have h : ∀ i j : Fin 23, (editedGram30 * groupedInverse editedLabel30 editedCoeff30 6750) i j =
      ((135000 : ℤ) • (1 : ZMatrix 23)) i j := by
    intro i
    fin_cases i <;> decide +kernel
  ext i j
  exact h i j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem no_editedGram30 {A : ZMatrix 23} (hA : IsSign A) (hd : A.det ≠ 0)
    (hG : gram A = editedGram30) : False := by
  have h0 (j : Fin 23) := label_sum_domain (k := 1) editedLabel30 0 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h1 (j : Fin 23) := label_sum_domain (k := 1) editedLabel30 1 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h2 (j : Fin 23) := label_sum_domain (k := 1) editedLabel30 2 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h3 (j : Fin 23) := label_sum_domain (k := 2) editedLabel30 3 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h4 (j : Fin 23) := label_sum_domain (k := 3) editedLabel30 4 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h5 (j : Fin 23) := label_sum_domain (k := 5) editedLabel30 5 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h6 (j : Fin 23) := label_sum_domain (k := 5) editedLabel30 6 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h7 (j : Fin 23) := label_sum_domain (k := 5) editedLabel30 7 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  let x0 : Fin 23 → Fin 2 := fun j => Classical.choose (h0 j)
  let x1 : Fin 23 → Fin 2 := fun j => Classical.choose (h1 j)
  let x2 : Fin 23 → Fin 2 := fun j => Classical.choose (h2 j)
  let x3 : Fin 23 → Fin 3 := fun j => Classical.choose (h3 j)
  let x4 : Fin 23 → Fin 4 := fun j => Classical.choose (h4 j)
  let x5 : Fin 23 → Fin 6 := fun j => Classical.choose (h5 j)
  let x6 : Fin 23 → Fin 6 := fun j => Classical.choose (h6 j)
  let x7 : Fin 23 → Fin 6 := fun j => Classical.choose (h7 j)
  have hx0 (j : Fin 23) : labelSum editedLabel30 (fun i => A i j) 0 = 2*((x0 j).val : ℤ)-1 := Classical.choose_spec (h0 j)
  have hx1 (j : Fin 23) : labelSum editedLabel30 (fun i => A i j) 1 = 2*((x1 j).val : ℤ)-1 := Classical.choose_spec (h1 j)
  have hx2 (j : Fin 23) : labelSum editedLabel30 (fun i => A i j) 2 = 2*((x2 j).val : ℤ)-1 := Classical.choose_spec (h2 j)
  have hx3 (j : Fin 23) : labelSum editedLabel30 (fun i => A i j) 3 = 2*((x3 j).val : ℤ)-2 := Classical.choose_spec (h3 j)
  have hx4 (j : Fin 23) : labelSum editedLabel30 (fun i => A i j) 4 = 2*((x4 j).val : ℤ)-3 := Classical.choose_spec (h4 j)
  have hx5 (j : Fin 23) : labelSum editedLabel30 (fun i => A i j) 5 = 2*((x5 j).val : ℤ)-5 := Classical.choose_spec (h5 j)
  have hx6 (j : Fin 23) : labelSum editedLabel30 (fun i => A i j) 6 = 2*((x6 j).val : ℤ)-5 := Classical.choose_spec (h6 j)
  have hx7 (j : Fin 23) : labelSum editedLabel30 (fun i => A i j) 7 = 2*((x7 j).val : ℤ)-5 := Classical.choose_spec (h7 j)
  have hp (j : Fin 23) : editedProfile30 (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (x7 j) := by
    have he := grouped_profile_equation A editedLabel30 editedCoeff30 6750 hA hd (by rw [hG]; exact editedInverse30) j
    rw [editedQuad30_expansion] at he
    unfold editedPoly30 at he
    rw [hx0 j, hx1 j, hx2 j, hx3 j, hx4 j, hx5 j, hx6 j, hx7 j] at he
    exact he
  have hm0 := label_sum_moment A editedLabel30 0 0
  rw [hG] at hm0
  have hv0 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel30 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel30 k = 0), editedGram30 i k) = (23 : ℤ) := by decide +kernel
  rw [hv0] at hm0
  have hm1 := label_sum_moment A editedLabel30 0 3
  rw [hG] at hm1
  have hv1 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel30 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel30 k = 3), editedGram30 i k) = (-2 : ℤ) := by decide +kernel
  rw [hv1] at hm1
  have hm2 := label_sum_moment A editedLabel30 0 4
  rw [hG] at hm2
  have hv2 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel30 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel30 k = 4), editedGram30 i k) = (-3 : ℤ) := by decide +kernel
  rw [hv2] at hm2
  have hm3 := label_sum_moment A editedLabel30 0 5
  rw [hG] at hm3
  have hv3 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel30 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel30 k = 5), editedGram30 i k) = (-5 : ℤ) := by decide +kernel
  rw [hv3] at hm3
  have hm4 := label_sum_moment A editedLabel30 0 6
  rw [hG] at hm4
  have hv4 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel30 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel30 k = 6), editedGram30 i k) = (-5 : ℤ) := by decide +kernel
  rw [hv4] at hm4
  have hm5 := label_sum_moment A editedLabel30 0 7
  rw [hG] at hm5
  have hv5 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel30 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel30 k = 7), editedGram30 i k) = (-5 : ℤ) := by decide +kernel
  rw [hv5] at hm5
  let f : Fin 23 → Fin 6 → ℤ := fun j => ![labelSum editedLabel30 (fun i => A i j) 0 * labelSum editedLabel30 (fun i => A i j) 0, labelSum editedLabel30 (fun i => A i j) 0 * labelSum editedLabel30 (fun i => A i j) 3, labelSum editedLabel30 (fun i => A i j) 0 * labelSum editedLabel30 (fun i => A i j) 4, labelSum editedLabel30 (fun i => A i j) 0 * labelSum editedLabel30 (fun i => A i j) 5, labelSum editedLabel30 (fun i => A i j) 0 * labelSum editedLabel30 (fun i => A i j) 6, labelSum editedLabel30 (fun i => A i j) 0 * labelSum editedLabel30 (fun i => A i j) 7]
  have hm : ∀ i : Fin 6, (∑ j, f j i) = (![23, -2, -3, -5, -5, -5] : Fin 6 → ℤ) i := by
    intro i
    fin_cases i
    · exact hm0
    · exact hm1
    · exact hm2
    · exact hm3
    · exact hm4
    · exact hm5
  apply modular_moment_obstruction (![2, 1, 2, 1, 1, 1] : Fin 6 → ℤ) (![23, -2, -3, -5, -5, -5] : Fin 6 → ℤ) f hm
  · intro j
    have h := editedProfile30_modular (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (x7 j) (hp j)
    have hs : (∑ i : Fin 6, (![2, 1, 2, 1, 1, 1] : Fin 6 → ℤ) i * f j i) =
        (2) * (labelSum editedLabel30 (fun i => A i j) 0 * labelSum editedLabel30 (fun i => A i j) 0) + (1) * (labelSum editedLabel30 (fun i => A i j) 0 * labelSum editedLabel30 (fun i => A i j) 3) + (2) * (labelSum editedLabel30 (fun i => A i j) 0 * labelSum editedLabel30 (fun i => A i j) 4) + (1) * (labelSum editedLabel30 (fun i => A i j) 0 * labelSum editedLabel30 (fun i => A i j) 5) + (1) * (labelSum editedLabel30 (fun i => A i j) 0 * labelSum editedLabel30 (fun i => A i j) 6) + (1) * (labelSum editedLabel30 (fun i => A i j) 0 * labelSum editedLabel30 (fun i => A i j) 7) := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
      change ((2) * (labelSum editedLabel30 (fun i => A i j) 0 * labelSum editedLabel30 (fun i => A i j) 0) + ((1) * (labelSum editedLabel30 (fun i => A i j) 0 * labelSum editedLabel30 (fun i => A i j) 3) + ((2) * (labelSum editedLabel30 (fun i => A i j) 0 * labelSum editedLabel30 (fun i => A i j) 4) + ((1) * (labelSum editedLabel30 (fun i => A i j) 0 * labelSum editedLabel30 (fun i => A i j) 5) + ((1) * (labelSum editedLabel30 (fun i => A i j) 0 * labelSum editedLabel30 (fun i => A i j) 6) + ((1) * (labelSum editedLabel30 (fun i => A i j) 0 * labelSum editedLabel30 (fun i => A i j) 7) + 0)))))) = _
      ring
    rw [hs, hx0 j, hx3 j, hx4 j, hx5 j, hx6 j, hx7 j]
    exact h
  · norm_num [Fin.sum_univ_succ]

end Hadamard
