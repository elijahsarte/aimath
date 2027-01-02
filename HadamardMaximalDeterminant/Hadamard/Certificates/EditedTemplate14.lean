module

public import Hadamard.Bounds.GroupedInverse
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- R16 representative 14: [1, 2, 5, 5, 5, 5], edited block pair [0, 1].
def editedLabel14 : Fin 23 → Fin 7 := ![0, 1, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6]
def editedCoeff14 : ZMatrix 7 := !![40, 50, -50, -25, -25, -25, -25; 50, 40, 50, -20, -20, -20, -20; -50, 50, 40, -25, -25, -25, -25; -25, -20, -25, 37, -17, -17, -17; -25, -20, -25, -17, 37, -17, -17; -25, -20, -25, -17, -17, 37, -17; -25, -20, -25, -17, -17, -17, 37]
def editedBlock14 : ZMatrix 7 := !![3, 3, -1, -1, -1, -1, -1; 3, 3, 3, -1, -1, -1, -1; -1, 3, 3, -1, -1, -1, -1; -1, -1, -1, 3, -1, -1, -1; -1, -1, -1, -1, 3, -1, -1; -1, -1, -1, -1, -1, 3, -1; -1, -1, -1, -1, -1, -1, 3]
def editedGram14 : ZMatrix 23 := Matrix.of fun i j =>
  if i = j then 23 else editedBlock14 (editedLabel14 i) (editedLabel14 j)

def editedPoly14 (s : Fin 7 → ℤ) : ℤ := (40) * s 0 * s 0 + (100) * s 0 * s 1 + (-100) * s 0 * s 2 + (-50) * s 0 * s 3 + (-50) * s 0 * s 4 + (-50) * s 0 * s 5 + (-50) * s 0 * s 6 + (40) * s 1 * s 1 + (100) * s 1 * s 2 + (-40) * s 1 * s 3 + (-40) * s 1 * s 4 + (-40) * s 1 * s 5 + (-40) * s 1 * s 6 + (40) * s 2 * s 2 + (-50) * s 2 * s 3 + (-50) * s 2 * s 4 + (-50) * s 2 * s 5 + (-50) * s 2 * s 6 + (37) * s 3 * s 3 + (-34) * s 3 * s 4 + (-34) * s 3 * s 5 + (-34) * s 3 * s 6 + (37) * s 4 * s 4 + (-34) * s 4 * s 5 + (-34) * s 4 * s 6 + (37) * s 5 * s 5 + (-34) * s 5 * s 6 + (37) * s 6 * s 6

theorem editedQuad14_expansion (s : Fin 7 → ℤ) : groupedQuad editedCoeff14 s = editedPoly14 s := by
  simp only [groupedQuad, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (((40) * s 0 * s 0 + ((50) * s 0 * s 1 + ((-50) * s 0 * s 2 + ((-25) * s 0 * s 3 + ((-25) * s 0 * s 4 + ((-25) * s 0 * s 5 + ((-25) * s 0 * s 6 + 0))))))) + (((50) * s 1 * s 0 + ((40) * s 1 * s 1 + ((50) * s 1 * s 2 + ((-20) * s 1 * s 3 + ((-20) * s 1 * s 4 + ((-20) * s 1 * s 5 + ((-20) * s 1 * s 6 + 0))))))) + (((-50) * s 2 * s 0 + ((50) * s 2 * s 1 + ((40) * s 2 * s 2 + ((-25) * s 2 * s 3 + ((-25) * s 2 * s 4 + ((-25) * s 2 * s 5 + ((-25) * s 2 * s 6 + 0))))))) + (((-25) * s 3 * s 0 + ((-20) * s 3 * s 1 + ((-25) * s 3 * s 2 + ((37) * s 3 * s 3 + ((-17) * s 3 * s 4 + ((-17) * s 3 * s 5 + ((-17) * s 3 * s 6 + 0))))))) + (((-25) * s 4 * s 0 + ((-20) * s 4 * s 1 + ((-25) * s 4 * s 2 + ((-17) * s 4 * s 3 + ((37) * s 4 * s 4 + ((-17) * s 4 * s 5 + ((-17) * s 4 * s 6 + 0))))))) + (((-25) * s 5 * s 0 + ((-20) * s 5 * s 1 + ((-25) * s 5 * s 2 + ((-17) * s 5 * s 3 + ((-17) * s 5 * s 4 + ((37) * s 5 * s 5 + ((-17) * s 5 * s 6 + 0))))))) + (((-25) * s 6 * s 0 + ((-20) * s 6 * s 1 + ((-25) * s 6 * s 2 + ((-17) * s 6 * s 3 + ((-17) * s 6 * s 4 + ((-17) * s 6 * s 5 + ((37) * s 6 * s 6 + 0))))))) + 0))))))) = editedPoly14 s
  unfold editedPoly14
  ring

def editedS14 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 6) (x4 : Fin 6) (x5 : Fin 6) (x6 : Fin 6) : Fin 7 → ℤ := ![2*(x0.val : ℤ)-1, 2*(x1.val : ℤ)-1, 2*(x2.val : ℤ)-1, 2*(x3.val : ℤ)-5, 2*(x4.val : ℤ)-5, 2*(x5.val : ℤ)-5, 2*(x6.val : ℤ)-5]
def editedProfile14 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 6) (x4 : Fin 6) (x5 : Fin 6) (x6 : Fin 6) : Prop := editedPoly14 (editedS14 x0 x1 x2 x3 x4 x5 x6) = 1620

set_option maxRecDepth 8192 in
set_option maxHeartbeats 60000000 in
theorem editedProfile14_modular (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) : ∀ (x3 : Fin 6) (x4 : Fin 6) (x5 : Fin 6) (x6 : Fin 6),
    editedProfile14 x0 x1 x2 x3 x4 x5 x6 → ((2) * ((editedS14 x0 x1 x2 x3 x4 x5 x6) 0 * (editedS14 x0 x1 x2 x3 x4 x5 x6) 0) + (1) * ((editedS14 x0 x1 x2 x3 x4 x5 x6) 0 * (editedS14 x0 x1 x2 x3 x4 x5 x6) 1) + (2) * ((editedS14 x0 x1 x2 x3 x4 x5 x6) 0 * (editedS14 x0 x1 x2 x3 x4 x5 x6) 2) + (1) * ((editedS14 x0 x1 x2 x3 x4 x5 x6) 1 * (editedS14 x0 x1 x2 x3 x4 x5 x6) 2)) % 3 = 0 := by
  unfold editedProfile14
  fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem editedInverse14 : editedGram14 * groupedInverse editedLabel14 editedCoeff14 540 =
    (10800 : ℤ) • (1 : ZMatrix 23) := by
  have h : ∀ i j : Fin 23, (editedGram14 * groupedInverse editedLabel14 editedCoeff14 540) i j =
      ((10800 : ℤ) • (1 : ZMatrix 23)) i j := by
    intro i
    fin_cases i <;> decide +kernel
  ext i j
  exact h i j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem no_editedGram14 {A : ZMatrix 23} (hA : IsSign A) (hd : A.det ≠ 0)
    (hG : gram A = editedGram14) : False := by
  have h0 (j : Fin 23) := label_sum_domain (k := 1) editedLabel14 0 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h1 (j : Fin 23) := label_sum_domain (k := 1) editedLabel14 1 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h2 (j : Fin 23) := label_sum_domain (k := 1) editedLabel14 2 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h3 (j : Fin 23) := label_sum_domain (k := 5) editedLabel14 3 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h4 (j : Fin 23) := label_sum_domain (k := 5) editedLabel14 4 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h5 (j : Fin 23) := label_sum_domain (k := 5) editedLabel14 5 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h6 (j : Fin 23) := label_sum_domain (k := 5) editedLabel14 6 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  let x0 : Fin 23 → Fin 2 := fun j => Classical.choose (h0 j)
  let x1 : Fin 23 → Fin 2 := fun j => Classical.choose (h1 j)
  let x2 : Fin 23 → Fin 2 := fun j => Classical.choose (h2 j)
  let x3 : Fin 23 → Fin 6 := fun j => Classical.choose (h3 j)
  let x4 : Fin 23 → Fin 6 := fun j => Classical.choose (h4 j)
  let x5 : Fin 23 → Fin 6 := fun j => Classical.choose (h5 j)
  let x6 : Fin 23 → Fin 6 := fun j => Classical.choose (h6 j)
  have hx0 (j : Fin 23) : labelSum editedLabel14 (fun i => A i j) 0 = 2*((x0 j).val : ℤ)-1 := Classical.choose_spec (h0 j)
  have hx1 (j : Fin 23) : labelSum editedLabel14 (fun i => A i j) 1 = 2*((x1 j).val : ℤ)-1 := Classical.choose_spec (h1 j)
  have hx2 (j : Fin 23) : labelSum editedLabel14 (fun i => A i j) 2 = 2*((x2 j).val : ℤ)-1 := Classical.choose_spec (h2 j)
  have hx3 (j : Fin 23) : labelSum editedLabel14 (fun i => A i j) 3 = 2*((x3 j).val : ℤ)-5 := Classical.choose_spec (h3 j)
  have hx4 (j : Fin 23) : labelSum editedLabel14 (fun i => A i j) 4 = 2*((x4 j).val : ℤ)-5 := Classical.choose_spec (h4 j)
  have hx5 (j : Fin 23) : labelSum editedLabel14 (fun i => A i j) 5 = 2*((x5 j).val : ℤ)-5 := Classical.choose_spec (h5 j)
  have hx6 (j : Fin 23) : labelSum editedLabel14 (fun i => A i j) 6 = 2*((x6 j).val : ℤ)-5 := Classical.choose_spec (h6 j)
  have hp (j : Fin 23) : editedProfile14 (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) := by
    have he := grouped_profile_equation A editedLabel14 editedCoeff14 540 hA hd (by rw [hG]; exact editedInverse14) j
    rw [editedQuad14_expansion] at he
    unfold editedPoly14 at he
    rw [hx0 j, hx1 j, hx2 j, hx3 j, hx4 j, hx5 j, hx6 j] at he
    exact he
  have hm0 := label_sum_moment A editedLabel14 0 0
  rw [hG] at hm0
  have hv0 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel14 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel14 k = 0), editedGram14 i k) = (23 : ℤ) := by decide +kernel
  rw [hv0] at hm0
  have hm1 := label_sum_moment A editedLabel14 0 1
  rw [hG] at hm1
  have hv1 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel14 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel14 k = 1), editedGram14 i k) = (3 : ℤ) := by decide +kernel
  rw [hv1] at hm1
  have hm2 := label_sum_moment A editedLabel14 0 2
  rw [hG] at hm2
  have hv2 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel14 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel14 k = 2), editedGram14 i k) = (-1 : ℤ) := by decide +kernel
  rw [hv2] at hm2
  have hm3 := label_sum_moment A editedLabel14 1 2
  rw [hG] at hm3
  have hv3 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel14 i = 1),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel14 k = 2), editedGram14 i k) = (3 : ℤ) := by decide +kernel
  rw [hv3] at hm3
  let f : Fin 23 → Fin 4 → ℤ := fun j => ![labelSum editedLabel14 (fun i => A i j) 0 * labelSum editedLabel14 (fun i => A i j) 0, labelSum editedLabel14 (fun i => A i j) 0 * labelSum editedLabel14 (fun i => A i j) 1, labelSum editedLabel14 (fun i => A i j) 0 * labelSum editedLabel14 (fun i => A i j) 2, labelSum editedLabel14 (fun i => A i j) 1 * labelSum editedLabel14 (fun i => A i j) 2]
  have hm : ∀ i : Fin 4, (∑ j, f j i) = (![23, 3, -1, 3] : Fin 4 → ℤ) i := by
    intro i
    fin_cases i
    · exact hm0
    · exact hm1
    · exact hm2
    · exact hm3
  apply modular_moment_obstruction (![2, 1, 2, 1] : Fin 4 → ℤ) (![23, 3, -1, 3] : Fin 4 → ℤ) f hm
  · intro j
    have h := editedProfile14_modular (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (hp j)
    have hs : (∑ i : Fin 4, (![2, 1, 2, 1] : Fin 4 → ℤ) i * f j i) =
        (2) * (labelSum editedLabel14 (fun i => A i j) 0 * labelSum editedLabel14 (fun i => A i j) 0) + (1) * (labelSum editedLabel14 (fun i => A i j) 0 * labelSum editedLabel14 (fun i => A i j) 1) + (2) * (labelSum editedLabel14 (fun i => A i j) 0 * labelSum editedLabel14 (fun i => A i j) 2) + (1) * (labelSum editedLabel14 (fun i => A i j) 1 * labelSum editedLabel14 (fun i => A i j) 2) := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
      change ((2) * (labelSum editedLabel14 (fun i => A i j) 0 * labelSum editedLabel14 (fun i => A i j) 0) + ((1) * (labelSum editedLabel14 (fun i => A i j) 0 * labelSum editedLabel14 (fun i => A i j) 1) + ((2) * (labelSum editedLabel14 (fun i => A i j) 0 * labelSum editedLabel14 (fun i => A i j) 2) + ((1) * (labelSum editedLabel14 (fun i => A i j) 1 * labelSum editedLabel14 (fun i => A i j) 2) + 0)))) = _
      ring
    rw [hs, hx0 j, hx1 j, hx2 j]
    exact h
  · norm_num [Fin.sum_univ_succ]

end Hadamard
