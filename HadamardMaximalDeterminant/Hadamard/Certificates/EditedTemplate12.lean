module

public import Hadamard.Bounds.GroupedInverse
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- R16 representative 12: [1, 2, 4, 4, 4, 8], edited block pair [1, 1].
def editedLabel12 : Fin 23 → Fin 7 := ![2, 0, 1, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6]
def editedCoeff12 : ZMatrix 7 := !![504, -585, -585, -390, -390, -390, -270; -585, 504, -585, -390, -390, -390, -270; -585, -585, 504, -390, -390, -390, -270; -390, -390, -390, 466, -260, -260, -180; -390, -390, -390, -260, 466, -260, -180; -390, -390, -390, -260, -260, 466, -180; -270, -270, -270, -180, -180, -180, 378]
def editedBlock12 : ZMatrix 7 := !![3, -1, -1, -1, -1, -1, -1; -1, 3, -1, -1, -1, -1, -1; -1, -1, 3, -1, -1, -1, -1; -1, -1, -1, 3, -1, -1, -1; -1, -1, -1, -1, 3, -1, -1; -1, -1, -1, -1, -1, 3, -1; -1, -1, -1, -1, -1, -1, 3]
def editedGram12 : ZMatrix 23 := Matrix.of fun i j =>
  if i = j then 23 else editedBlock12 (editedLabel12 i) (editedLabel12 j)

def editedPoly12 (s : Fin 7 → ℤ) : ℤ := (504) * s 0 * s 0 + (-1170) * s 0 * s 1 + (-1170) * s 0 * s 2 + (-780) * s 0 * s 3 + (-780) * s 0 * s 4 + (-780) * s 0 * s 5 + (-540) * s 0 * s 6 + (504) * s 1 * s 1 + (-1170) * s 1 * s 2 + (-780) * s 1 * s 3 + (-780) * s 1 * s 4 + (-780) * s 1 * s 5 + (-540) * s 1 * s 6 + (504) * s 2 * s 2 + (-780) * s 2 * s 3 + (-780) * s 2 * s 4 + (-780) * s 2 * s 5 + (-540) * s 2 * s 6 + (466) * s 3 * s 3 + (-520) * s 3 * s 4 + (-520) * s 3 * s 5 + (-360) * s 3 * s 6 + (466) * s 4 * s 4 + (-520) * s 4 * s 5 + (-360) * s 4 * s 6 + (466) * s 5 * s 5 + (-360) * s 5 * s 6 + (378) * s 6 * s 6

theorem editedQuad12_expansion (s : Fin 7 → ℤ) : groupedQuad editedCoeff12 s = editedPoly12 s := by
  simp only [groupedQuad, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (((504) * s 0 * s 0 + ((-585) * s 0 * s 1 + ((-585) * s 0 * s 2 + ((-390) * s 0 * s 3 + ((-390) * s 0 * s 4 + ((-390) * s 0 * s 5 + ((-270) * s 0 * s 6 + 0))))))) + (((-585) * s 1 * s 0 + ((504) * s 1 * s 1 + ((-585) * s 1 * s 2 + ((-390) * s 1 * s 3 + ((-390) * s 1 * s 4 + ((-390) * s 1 * s 5 + ((-270) * s 1 * s 6 + 0))))))) + (((-585) * s 2 * s 0 + ((-585) * s 2 * s 1 + ((504) * s 2 * s 2 + ((-390) * s 2 * s 3 + ((-390) * s 2 * s 4 + ((-390) * s 2 * s 5 + ((-270) * s 2 * s 6 + 0))))))) + (((-390) * s 3 * s 0 + ((-390) * s 3 * s 1 + ((-390) * s 3 * s 2 + ((466) * s 3 * s 3 + ((-260) * s 3 * s 4 + ((-260) * s 3 * s 5 + ((-180) * s 3 * s 6 + 0))))))) + (((-390) * s 4 * s 0 + ((-390) * s 4 * s 1 + ((-390) * s 4 * s 2 + ((-260) * s 4 * s 3 + ((466) * s 4 * s 4 + ((-260) * s 4 * s 5 + ((-180) * s 4 * s 6 + 0))))))) + (((-390) * s 5 * s 0 + ((-390) * s 5 * s 1 + ((-390) * s 5 * s 2 + ((-260) * s 5 * s 3 + ((-260) * s 5 * s 4 + ((466) * s 5 * s 5 + ((-180) * s 5 * s 6 + 0))))))) + (((-270) * s 6 * s 0 + ((-270) * s 6 * s 1 + ((-270) * s 6 * s 2 + ((-180) * s 6 * s 3 + ((-180) * s 6 * s 4 + ((-180) * s 6 * s 5 + ((378) * s 6 * s 6 + 0))))))) + 0))))))) = editedPoly12 s
  unfold editedPoly12
  ring

def editedS12 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 5) (x4 : Fin 5) (x5 : Fin 5) (x6 : Fin 9) : Fin 7 → ℤ := ![2*(x0.val : ℤ)-1, 2*(x1.val : ℤ)-1, 2*(x2.val : ℤ)-1, 2*(x3.val : ℤ)-4, 2*(x4.val : ℤ)-4, 2*(x5.val : ℤ)-4, 2*(x6.val : ℤ)-8]
def editedProfile12 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 5) (x4 : Fin 5) (x5 : Fin 5) (x6 : Fin 9) : Prop := editedPoly12 (editedS12 x0 x1 x2 x3 x4 x5 x6) = 19602

set_option maxRecDepth 8192 in
set_option maxHeartbeats 60000000 in
theorem editedProfile12_modular (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) : ∀ (x3 : Fin 5) (x4 : Fin 5) (x5 : Fin 5) (x6 : Fin 9),
    editedProfile12 x0 x1 x2 x3 x4 x5 x6 → ((2) * ((editedS12 x0 x1 x2 x3 x4 x5 x6) 0 * (editedS12 x0 x1 x2 x3 x4 x5 x6) 0) + (2) * ((editedS12 x0 x1 x2 x3 x4 x5 x6) 0 * (editedS12 x0 x1 x2 x3 x4 x5 x6) 3) + (1) * ((editedS12 x0 x1 x2 x3 x4 x5 x6) 0 * (editedS12 x0 x1 x2 x3 x4 x5 x6) 6) + (1) * ((editedS12 x0 x1 x2 x3 x4 x5 x6) 3 * (editedS12 x0 x1 x2 x3 x4 x5 x6) 6)) % 3 = 0 := by
  unfold editedProfile12
  fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem editedInverse12 : editedGram12 * groupedInverse editedLabel12 editedCoeff12 6534 =
    (130680 : ℤ) • (1 : ZMatrix 23) := by
  have h : ∀ i j : Fin 23, (editedGram12 * groupedInverse editedLabel12 editedCoeff12 6534) i j =
      ((130680 : ℤ) • (1 : ZMatrix 23)) i j := by
    intro i
    fin_cases i <;> decide +kernel
  ext i j
  exact h i j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem no_editedGram12 {A : ZMatrix 23} (hA : IsSign A) (hd : A.det ≠ 0)
    (hG : gram A = editedGram12) : False := by
  have h0 (j : Fin 23) := label_sum_domain (k := 1) editedLabel12 0 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h1 (j : Fin 23) := label_sum_domain (k := 1) editedLabel12 1 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h2 (j : Fin 23) := label_sum_domain (k := 1) editedLabel12 2 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h3 (j : Fin 23) := label_sum_domain (k := 4) editedLabel12 3 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h4 (j : Fin 23) := label_sum_domain (k := 4) editedLabel12 4 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h5 (j : Fin 23) := label_sum_domain (k := 4) editedLabel12 5 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h6 (j : Fin 23) := label_sum_domain (k := 8) editedLabel12 6 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  let x0 : Fin 23 → Fin 2 := fun j => Classical.choose (h0 j)
  let x1 : Fin 23 → Fin 2 := fun j => Classical.choose (h1 j)
  let x2 : Fin 23 → Fin 2 := fun j => Classical.choose (h2 j)
  let x3 : Fin 23 → Fin 5 := fun j => Classical.choose (h3 j)
  let x4 : Fin 23 → Fin 5 := fun j => Classical.choose (h4 j)
  let x5 : Fin 23 → Fin 5 := fun j => Classical.choose (h5 j)
  let x6 : Fin 23 → Fin 9 := fun j => Classical.choose (h6 j)
  have hx0 (j : Fin 23) : labelSum editedLabel12 (fun i => A i j) 0 = 2*((x0 j).val : ℤ)-1 := Classical.choose_spec (h0 j)
  have hx1 (j : Fin 23) : labelSum editedLabel12 (fun i => A i j) 1 = 2*((x1 j).val : ℤ)-1 := Classical.choose_spec (h1 j)
  have hx2 (j : Fin 23) : labelSum editedLabel12 (fun i => A i j) 2 = 2*((x2 j).val : ℤ)-1 := Classical.choose_spec (h2 j)
  have hx3 (j : Fin 23) : labelSum editedLabel12 (fun i => A i j) 3 = 2*((x3 j).val : ℤ)-4 := Classical.choose_spec (h3 j)
  have hx4 (j : Fin 23) : labelSum editedLabel12 (fun i => A i j) 4 = 2*((x4 j).val : ℤ)-4 := Classical.choose_spec (h4 j)
  have hx5 (j : Fin 23) : labelSum editedLabel12 (fun i => A i j) 5 = 2*((x5 j).val : ℤ)-4 := Classical.choose_spec (h5 j)
  have hx6 (j : Fin 23) : labelSum editedLabel12 (fun i => A i j) 6 = 2*((x6 j).val : ℤ)-8 := Classical.choose_spec (h6 j)
  have hp (j : Fin 23) : editedProfile12 (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) := by
    have he := grouped_profile_equation A editedLabel12 editedCoeff12 6534 hA hd (by rw [hG]; exact editedInverse12) j
    rw [editedQuad12_expansion] at he
    unfold editedPoly12 at he
    rw [hx0 j, hx1 j, hx2 j, hx3 j, hx4 j, hx5 j, hx6 j] at he
    exact he
  have hm0 := label_sum_moment A editedLabel12 0 0
  rw [hG] at hm0
  have hv0 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel12 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel12 k = 0), editedGram12 i k) = (23 : ℤ) := by decide +kernel
  rw [hv0] at hm0
  have hm1 := label_sum_moment A editedLabel12 0 3
  rw [hG] at hm1
  have hv1 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel12 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel12 k = 3), editedGram12 i k) = (-4 : ℤ) := by decide +kernel
  rw [hv1] at hm1
  have hm2 := label_sum_moment A editedLabel12 0 6
  rw [hG] at hm2
  have hv2 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel12 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel12 k = 6), editedGram12 i k) = (-8 : ℤ) := by decide +kernel
  rw [hv2] at hm2
  have hm3 := label_sum_moment A editedLabel12 3 6
  rw [hG] at hm3
  have hv3 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel12 i = 3),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel12 k = 6), editedGram12 i k) = (-32 : ℤ) := by decide +kernel
  rw [hv3] at hm3
  let f : Fin 23 → Fin 4 → ℤ := fun j => ![labelSum editedLabel12 (fun i => A i j) 0 * labelSum editedLabel12 (fun i => A i j) 0, labelSum editedLabel12 (fun i => A i j) 0 * labelSum editedLabel12 (fun i => A i j) 3, labelSum editedLabel12 (fun i => A i j) 0 * labelSum editedLabel12 (fun i => A i j) 6, labelSum editedLabel12 (fun i => A i j) 3 * labelSum editedLabel12 (fun i => A i j) 6]
  have hm : ∀ i : Fin 4, (∑ j, f j i) = (![23, -4, -8, -32] : Fin 4 → ℤ) i := by
    intro i
    fin_cases i
    · exact hm0
    · exact hm1
    · exact hm2
    · exact hm3
  apply modular_moment_obstruction (![2, 2, 1, 1] : Fin 4 → ℤ) (![23, -4, -8, -32] : Fin 4 → ℤ) f hm
  · intro j
    have h := editedProfile12_modular (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (hp j)
    have hs : (∑ i : Fin 4, (![2, 2, 1, 1] : Fin 4 → ℤ) i * f j i) =
        (2) * (labelSum editedLabel12 (fun i => A i j) 0 * labelSum editedLabel12 (fun i => A i j) 0) + (2) * (labelSum editedLabel12 (fun i => A i j) 0 * labelSum editedLabel12 (fun i => A i j) 3) + (1) * (labelSum editedLabel12 (fun i => A i j) 0 * labelSum editedLabel12 (fun i => A i j) 6) + (1) * (labelSum editedLabel12 (fun i => A i j) 3 * labelSum editedLabel12 (fun i => A i j) 6) := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
      change ((2) * (labelSum editedLabel12 (fun i => A i j) 0 * labelSum editedLabel12 (fun i => A i j) 0) + ((2) * (labelSum editedLabel12 (fun i => A i j) 0 * labelSum editedLabel12 (fun i => A i j) 3) + ((1) * (labelSum editedLabel12 (fun i => A i j) 0 * labelSum editedLabel12 (fun i => A i j) 6) + ((1) * (labelSum editedLabel12 (fun i => A i j) 3 * labelSum editedLabel12 (fun i => A i j) 6) + 0)))) = _
      ring
    rw [hs, hx0 j, hx3 j, hx6 j]
    exact h
  · norm_num [Fin.sum_univ_succ]

end Hadamard
