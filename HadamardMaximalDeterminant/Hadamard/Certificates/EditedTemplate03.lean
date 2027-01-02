module

public import Hadamard.Bounds.GroupedInverse
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- R16 representative 3: [1, 1, 2, 5, 5, 9], edited block pair [0, 1].
def editedLabel03 : Fin 23 → Fin 6 := ![0, 1, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5]
def editedCoeff03 : ZMatrix 6 := !![150, 150, -100, -70, -70, -50; 150, 150, -100, -70, -70, -50; -100, -100, 150, -70, -70, -50; -70, -70, -70, 126, -49, -35; -70, -70, -70, -49, 126, -35; -50, -50, -50, -35, -35, 100]
def editedBlock03 : ZMatrix 6 := !![3, 3, -1, -1, -1, -1; 3, 3, -1, -1, -1, -1; -1, -1, 3, -1, -1, -1; -1, -1, -1, 3, -1, -1; -1, -1, -1, -1, 3, -1; -1, -1, -1, -1, -1, 3]
def editedGram03 : ZMatrix 23 := Matrix.of fun i j =>
  if i = j then 23 else editedBlock03 (editedLabel03 i) (editedLabel03 j)

def editedPoly03 (s : Fin 6 → ℤ) : ℤ := (150) * s 0 * s 0 + (300) * s 0 * s 1 + (-200) * s 0 * s 2 + (-140) * s 0 * s 3 + (-140) * s 0 * s 4 + (-100) * s 0 * s 5 + (150) * s 1 * s 1 + (-200) * s 1 * s 2 + (-140) * s 1 * s 3 + (-140) * s 1 * s 4 + (-100) * s 1 * s 5 + (150) * s 2 * s 2 + (-140) * s 2 * s 3 + (-140) * s 2 * s 4 + (-100) * s 2 * s 5 + (126) * s 3 * s 3 + (-98) * s 3 * s 4 + (-70) * s 3 * s 5 + (126) * s 4 * s 4 + (-70) * s 4 * s 5 + (100) * s 5 * s 5

theorem editedQuad03_expansion (s : Fin 6 → ℤ) : groupedQuad editedCoeff03 s = editedPoly03 s := by
  simp only [groupedQuad, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (((150) * s 0 * s 0 + ((150) * s 0 * s 1 + ((-100) * s 0 * s 2 + ((-70) * s 0 * s 3 + ((-70) * s 0 * s 4 + ((-50) * s 0 * s 5 + 0)))))) + (((150) * s 1 * s 0 + ((150) * s 1 * s 1 + ((-100) * s 1 * s 2 + ((-70) * s 1 * s 3 + ((-70) * s 1 * s 4 + ((-50) * s 1 * s 5 + 0)))))) + (((-100) * s 2 * s 0 + ((-100) * s 2 * s 1 + ((150) * s 2 * s 2 + ((-70) * s 2 * s 3 + ((-70) * s 2 * s 4 + ((-50) * s 2 * s 5 + 0)))))) + (((-70) * s 3 * s 0 + ((-70) * s 3 * s 1 + ((-70) * s 3 * s 2 + ((126) * s 3 * s 3 + ((-49) * s 3 * s 4 + ((-35) * s 3 * s 5 + 0)))))) + (((-70) * s 4 * s 0 + ((-70) * s 4 * s 1 + ((-70) * s 4 * s 2 + ((-49) * s 4 * s 3 + ((126) * s 4 * s 4 + ((-35) * s 4 * s 5 + 0)))))) + (((-50) * s 5 * s 0 + ((-50) * s 5 * s 1 + ((-50) * s 5 * s 2 + ((-35) * s 5 * s 3 + ((-35) * s 5 * s 4 + ((100) * s 5 * s 5 + 0)))))) + 0)))))) = editedPoly03 s
  unfold editedPoly03
  ring

def editedS03 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 3) (x3 : Fin 6) (x4 : Fin 6) (x5 : Fin 10) : Fin 6 → ℤ := ![2*(x0.val : ℤ)-1, 2*(x1.val : ℤ)-1, 2*(x2.val : ℤ)-2, 2*(x3.val : ℤ)-5, 2*(x4.val : ℤ)-5, 2*(x5.val : ℤ)-9]
def editedProfile03 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 3) (x3 : Fin 6) (x4 : Fin 6) (x5 : Fin 10) : Prop := editedPoly03 (editedS03 x0 x1 x2 x3 x4 x5) = 5250

set_option maxRecDepth 8192 in
set_option maxHeartbeats 60000000 in
theorem editedProfile03_modular (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 3) : ∀ (x3 : Fin 6) (x4 : Fin 6) (x5 : Fin 10),
    editedProfile03 x0 x1 x2 x3 x4 x5 → ((2) * ((editedS03 x0 x1 x2 x3 x4 x5) 0 * (editedS03 x0 x1 x2 x3 x4 x5) 0) + (1) * ((editedS03 x0 x1 x2 x3 x4 x5) 0 * (editedS03 x0 x1 x2 x3 x4 x5) 1) + (2) * ((editedS03 x0 x1 x2 x3 x4 x5) 0 * (editedS03 x0 x1 x2 x3 x4 x5) 2) + (1) * ((editedS03 x0 x1 x2 x3 x4 x5) 0 * (editedS03 x0 x1 x2 x3 x4 x5) 4) + (2) * ((editedS03 x0 x1 x2 x3 x4 x5) 1 * (editedS03 x0 x1 x2 x3 x4 x5) 2) + (1) * ((editedS03 x0 x1 x2 x3 x4 x5) 1 * (editedS03 x0 x1 x2 x3 x4 x5) 4) + (2) * ((editedS03 x0 x1 x2 x3 x4 x5) 2 * (editedS03 x0 x1 x2 x3 x4 x5) 2) + (1) * ((editedS03 x0 x1 x2 x3 x4 x5) 2 * (editedS03 x0 x1 x2 x3 x4 x5) 3) + (2) * ((editedS03 x0 x1 x2 x3 x4 x5) 3 * (editedS03 x0 x1 x2 x3 x4 x5) 3) + (1) * ((editedS03 x0 x1 x2 x3 x4 x5) 3 * (editedS03 x0 x1 x2 x3 x4 x5) 5) + (1) * ((editedS03 x0 x1 x2 x3 x4 x5) 4 * (editedS03 x0 x1 x2 x3 x4 x5) 5)) % 3 = 0 := by
  unfold editedProfile03
  fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem editedInverse03 : editedGram03 * groupedInverse editedLabel03 editedCoeff03 1750 =
    (35000 : ℤ) • (1 : ZMatrix 23) := by
  have h : ∀ i j : Fin 23, (editedGram03 * groupedInverse editedLabel03 editedCoeff03 1750) i j =
      ((35000 : ℤ) • (1 : ZMatrix 23)) i j := by
    intro i
    fin_cases i <;> decide +kernel
  ext i j
  exact h i j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem no_editedGram03 {A : ZMatrix 23} (hA : IsSign A) (hd : A.det ≠ 0)
    (hG : gram A = editedGram03) : False := by
  have h0 (j : Fin 23) := label_sum_domain (k := 1) editedLabel03 0 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h1 (j : Fin 23) := label_sum_domain (k := 1) editedLabel03 1 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h2 (j : Fin 23) := label_sum_domain (k := 2) editedLabel03 2 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h3 (j : Fin 23) := label_sum_domain (k := 5) editedLabel03 3 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h4 (j : Fin 23) := label_sum_domain (k := 5) editedLabel03 4 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h5 (j : Fin 23) := label_sum_domain (k := 9) editedLabel03 5 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  let x0 : Fin 23 → Fin 2 := fun j => Classical.choose (h0 j)
  let x1 : Fin 23 → Fin 2 := fun j => Classical.choose (h1 j)
  let x2 : Fin 23 → Fin 3 := fun j => Classical.choose (h2 j)
  let x3 : Fin 23 → Fin 6 := fun j => Classical.choose (h3 j)
  let x4 : Fin 23 → Fin 6 := fun j => Classical.choose (h4 j)
  let x5 : Fin 23 → Fin 10 := fun j => Classical.choose (h5 j)
  have hx0 (j : Fin 23) : labelSum editedLabel03 (fun i => A i j) 0 = 2*((x0 j).val : ℤ)-1 := Classical.choose_spec (h0 j)
  have hx1 (j : Fin 23) : labelSum editedLabel03 (fun i => A i j) 1 = 2*((x1 j).val : ℤ)-1 := Classical.choose_spec (h1 j)
  have hx2 (j : Fin 23) : labelSum editedLabel03 (fun i => A i j) 2 = 2*((x2 j).val : ℤ)-2 := Classical.choose_spec (h2 j)
  have hx3 (j : Fin 23) : labelSum editedLabel03 (fun i => A i j) 3 = 2*((x3 j).val : ℤ)-5 := Classical.choose_spec (h3 j)
  have hx4 (j : Fin 23) : labelSum editedLabel03 (fun i => A i j) 4 = 2*((x4 j).val : ℤ)-5 := Classical.choose_spec (h4 j)
  have hx5 (j : Fin 23) : labelSum editedLabel03 (fun i => A i j) 5 = 2*((x5 j).val : ℤ)-9 := Classical.choose_spec (h5 j)
  have hp (j : Fin 23) : editedProfile03 (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) := by
    have he := grouped_profile_equation A editedLabel03 editedCoeff03 1750 hA hd (by rw [hG]; exact editedInverse03) j
    rw [editedQuad03_expansion] at he
    unfold editedPoly03 at he
    rw [hx0 j, hx1 j, hx2 j, hx3 j, hx4 j, hx5 j] at he
    exact he
  have hm0 := label_sum_moment A editedLabel03 0 0
  rw [hG] at hm0
  have hv0 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel03 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel03 k = 0), editedGram03 i k) = (23 : ℤ) := by decide +kernel
  rw [hv0] at hm0
  have hm1 := label_sum_moment A editedLabel03 0 1
  rw [hG] at hm1
  have hv1 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel03 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel03 k = 1), editedGram03 i k) = (3 : ℤ) := by decide +kernel
  rw [hv1] at hm1
  have hm2 := label_sum_moment A editedLabel03 0 2
  rw [hG] at hm2
  have hv2 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel03 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel03 k = 2), editedGram03 i k) = (-2 : ℤ) := by decide +kernel
  rw [hv2] at hm2
  have hm3 := label_sum_moment A editedLabel03 0 4
  rw [hG] at hm3
  have hv3 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel03 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel03 k = 4), editedGram03 i k) = (-5 : ℤ) := by decide +kernel
  rw [hv3] at hm3
  have hm4 := label_sum_moment A editedLabel03 1 2
  rw [hG] at hm4
  have hv4 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel03 i = 1),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel03 k = 2), editedGram03 i k) = (-2 : ℤ) := by decide +kernel
  rw [hv4] at hm4
  have hm5 := label_sum_moment A editedLabel03 1 4
  rw [hG] at hm5
  have hv5 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel03 i = 1),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel03 k = 4), editedGram03 i k) = (-5 : ℤ) := by decide +kernel
  rw [hv5] at hm5
  have hm6 := label_sum_moment A editedLabel03 2 2
  rw [hG] at hm6
  have hv6 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel03 i = 2),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel03 k = 2), editedGram03 i k) = (52 : ℤ) := by decide +kernel
  rw [hv6] at hm6
  have hm7 := label_sum_moment A editedLabel03 2 3
  rw [hG] at hm7
  have hv7 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel03 i = 2),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel03 k = 3), editedGram03 i k) = (-10 : ℤ) := by decide +kernel
  rw [hv7] at hm7
  have hm8 := label_sum_moment A editedLabel03 3 3
  rw [hG] at hm8
  have hv8 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel03 i = 3),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel03 k = 3), editedGram03 i k) = (175 : ℤ) := by decide +kernel
  rw [hv8] at hm8
  have hm9 := label_sum_moment A editedLabel03 3 5
  rw [hG] at hm9
  have hv9 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel03 i = 3),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel03 k = 5), editedGram03 i k) = (-45 : ℤ) := by decide +kernel
  rw [hv9] at hm9
  have hm10 := label_sum_moment A editedLabel03 4 5
  rw [hG] at hm10
  have hv10 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel03 i = 4),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel03 k = 5), editedGram03 i k) = (-45 : ℤ) := by decide +kernel
  rw [hv10] at hm10
  let f : Fin 23 → Fin 11 → ℤ := fun j => ![labelSum editedLabel03 (fun i => A i j) 0 * labelSum editedLabel03 (fun i => A i j) 0, labelSum editedLabel03 (fun i => A i j) 0 * labelSum editedLabel03 (fun i => A i j) 1, labelSum editedLabel03 (fun i => A i j) 0 * labelSum editedLabel03 (fun i => A i j) 2, labelSum editedLabel03 (fun i => A i j) 0 * labelSum editedLabel03 (fun i => A i j) 4, labelSum editedLabel03 (fun i => A i j) 1 * labelSum editedLabel03 (fun i => A i j) 2, labelSum editedLabel03 (fun i => A i j) 1 * labelSum editedLabel03 (fun i => A i j) 4, labelSum editedLabel03 (fun i => A i j) 2 * labelSum editedLabel03 (fun i => A i j) 2, labelSum editedLabel03 (fun i => A i j) 2 * labelSum editedLabel03 (fun i => A i j) 3, labelSum editedLabel03 (fun i => A i j) 3 * labelSum editedLabel03 (fun i => A i j) 3, labelSum editedLabel03 (fun i => A i j) 3 * labelSum editedLabel03 (fun i => A i j) 5, labelSum editedLabel03 (fun i => A i j) 4 * labelSum editedLabel03 (fun i => A i j) 5]
  have hm : ∀ i : Fin 11, (∑ j, f j i) = (![23, 3, -2, -5, -2, -5, 52, -10, 175, -45, -45] : Fin 11 → ℤ) i := by
    intro i
    fin_cases i
    · exact hm0
    · exact hm1
    · exact hm2
    · exact hm3
    · exact hm4
    · exact hm5
    · exact hm6
    · exact hm7
    · exact hm8
    · exact hm9
    · exact hm10
  apply modular_moment_obstruction (![2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 1] : Fin 11 → ℤ) (![23, 3, -2, -5, -2, -5, 52, -10, 175, -45, -45] : Fin 11 → ℤ) f hm
  · intro j
    have h := editedProfile03_modular (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (hp j)
    have hs : (∑ i : Fin 11, (![2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 1] : Fin 11 → ℤ) i * f j i) =
        (2) * (labelSum editedLabel03 (fun i => A i j) 0 * labelSum editedLabel03 (fun i => A i j) 0) + (1) * (labelSum editedLabel03 (fun i => A i j) 0 * labelSum editedLabel03 (fun i => A i j) 1) + (2) * (labelSum editedLabel03 (fun i => A i j) 0 * labelSum editedLabel03 (fun i => A i j) 2) + (1) * (labelSum editedLabel03 (fun i => A i j) 0 * labelSum editedLabel03 (fun i => A i j) 4) + (2) * (labelSum editedLabel03 (fun i => A i j) 1 * labelSum editedLabel03 (fun i => A i j) 2) + (1) * (labelSum editedLabel03 (fun i => A i j) 1 * labelSum editedLabel03 (fun i => A i j) 4) + (2) * (labelSum editedLabel03 (fun i => A i j) 2 * labelSum editedLabel03 (fun i => A i j) 2) + (1) * (labelSum editedLabel03 (fun i => A i j) 2 * labelSum editedLabel03 (fun i => A i j) 3) + (2) * (labelSum editedLabel03 (fun i => A i j) 3 * labelSum editedLabel03 (fun i => A i j) 3) + (1) * (labelSum editedLabel03 (fun i => A i j) 3 * labelSum editedLabel03 (fun i => A i j) 5) + (1) * (labelSum editedLabel03 (fun i => A i j) 4 * labelSum editedLabel03 (fun i => A i j) 5) := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
      change ((2) * (labelSum editedLabel03 (fun i => A i j) 0 * labelSum editedLabel03 (fun i => A i j) 0) + ((1) * (labelSum editedLabel03 (fun i => A i j) 0 * labelSum editedLabel03 (fun i => A i j) 1) + ((2) * (labelSum editedLabel03 (fun i => A i j) 0 * labelSum editedLabel03 (fun i => A i j) 2) + ((1) * (labelSum editedLabel03 (fun i => A i j) 0 * labelSum editedLabel03 (fun i => A i j) 4) + ((2) * (labelSum editedLabel03 (fun i => A i j) 1 * labelSum editedLabel03 (fun i => A i j) 2) + ((1) * (labelSum editedLabel03 (fun i => A i j) 1 * labelSum editedLabel03 (fun i => A i j) 4) + ((2) * (labelSum editedLabel03 (fun i => A i j) 2 * labelSum editedLabel03 (fun i => A i j) 2) + ((1) * (labelSum editedLabel03 (fun i => A i j) 2 * labelSum editedLabel03 (fun i => A i j) 3) + ((2) * (labelSum editedLabel03 (fun i => A i j) 3 * labelSum editedLabel03 (fun i => A i j) 3) + ((1) * (labelSum editedLabel03 (fun i => A i j) 3 * labelSum editedLabel03 (fun i => A i j) 5) + ((1) * (labelSum editedLabel03 (fun i => A i j) 4 * labelSum editedLabel03 (fun i => A i j) 5) + 0))))))))))) = _
      ring
    rw [hs, hx0 j, hx1 j, hx2 j, hx3 j, hx4 j, hx5 j]
    exact h
  · norm_num [Fin.sum_univ_succ]

end Hadamard
