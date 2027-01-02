module

public import Hadamard.Bounds.GroupedInverse
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- R16 representative 8: [1, 1, 5, 5, 5, 6], edited block pair [0, 5].
def editedLabel08 : Fin 23 → Fin 7 := ![0, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 1, 6, 6, 6, 6, 6]
def editedCoeff08 : ZMatrix 7 := !![-60, 950, -225, -135, -135, -135, -230; 950, -110, -50, -30, -30, -30, 270; -225, -50, 240, -145, -145, -145, -140; -135, -30, -145, 202, -87, -87, -84; -135, -30, -145, -87, 202, -87, -84; -135, -30, -145, -87, -87, 202, -84; -230, 270, -140, -84, -84, -84, 178]
def editedBlock08 : ZMatrix 7 := !![3, 7, -1, -1, -1, -1, -1; 7, 3, -1, -1, -1, -1, 3; -1, -1, 3, -1, -1, -1, -1; -1, -1, -1, 3, -1, -1, -1; -1, -1, -1, -1, 3, -1, -1; -1, -1, -1, -1, -1, 3, -1; -1, 3, -1, -1, -1, -1, 3]
def editedGram08 : ZMatrix 23 := Matrix.of fun i j =>
  if i = j then 23 else editedBlock08 (editedLabel08 i) (editedLabel08 j)

def editedPoly08 (s : Fin 7 → ℤ) : ℤ := (-60) * s 0 * s 0 + (1900) * s 0 * s 1 + (-450) * s 0 * s 2 + (-270) * s 0 * s 3 + (-270) * s 0 * s 4 + (-270) * s 0 * s 5 + (-460) * s 0 * s 6 + (-110) * s 1 * s 1 + (-100) * s 1 * s 2 + (-60) * s 1 * s 3 + (-60) * s 1 * s 4 + (-60) * s 1 * s 5 + (540) * s 1 * s 6 + (240) * s 2 * s 2 + (-290) * s 2 * s 3 + (-290) * s 2 * s 4 + (-290) * s 2 * s 5 + (-280) * s 2 * s 6 + (202) * s 3 * s 3 + (-174) * s 3 * s 4 + (-174) * s 3 * s 5 + (-168) * s 3 * s 6 + (202) * s 4 * s 4 + (-174) * s 4 * s 5 + (-168) * s 4 * s 6 + (202) * s 5 * s 5 + (-168) * s 5 * s 6 + (178) * s 6 * s 6

theorem editedQuad08_expansion (s : Fin 7 → ℤ) : groupedQuad editedCoeff08 s = editedPoly08 s := by
  simp only [groupedQuad, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (((-60) * s 0 * s 0 + ((950) * s 0 * s 1 + ((-225) * s 0 * s 2 + ((-135) * s 0 * s 3 + ((-135) * s 0 * s 4 + ((-135) * s 0 * s 5 + ((-230) * s 0 * s 6 + 0))))))) + (((950) * s 1 * s 0 + ((-110) * s 1 * s 1 + ((-50) * s 1 * s 2 + ((-30) * s 1 * s 3 + ((-30) * s 1 * s 4 + ((-30) * s 1 * s 5 + ((270) * s 1 * s 6 + 0))))))) + (((-225) * s 2 * s 0 + ((-50) * s 2 * s 1 + ((240) * s 2 * s 2 + ((-145) * s 2 * s 3 + ((-145) * s 2 * s 4 + ((-145) * s 2 * s 5 + ((-140) * s 2 * s 6 + 0))))))) + (((-135) * s 3 * s 0 + ((-30) * s 3 * s 1 + ((-145) * s 3 * s 2 + ((202) * s 3 * s 3 + ((-87) * s 3 * s 4 + ((-87) * s 3 * s 5 + ((-84) * s 3 * s 6 + 0))))))) + (((-135) * s 4 * s 0 + ((-30) * s 4 * s 1 + ((-145) * s 4 * s 2 + ((-87) * s 4 * s 3 + ((202) * s 4 * s 4 + ((-87) * s 4 * s 5 + ((-84) * s 4 * s 6 + 0))))))) + (((-135) * s 5 * s 0 + ((-30) * s 5 * s 1 + ((-145) * s 5 * s 2 + ((-87) * s 5 * s 3 + ((-87) * s 5 * s 4 + ((202) * s 5 * s 5 + ((-84) * s 5 * s 6 + 0))))))) + (((-230) * s 6 * s 0 + ((270) * s 6 * s 1 + ((-140) * s 6 * s 2 + ((-84) * s 6 * s 3 + ((-84) * s 6 * s 4 + ((-84) * s 6 * s 5 + ((178) * s 6 * s 6 + 0))))))) + 0))))))) = editedPoly08 s
  unfold editedPoly08
  ring

def editedS08 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 6) (x4 : Fin 6) (x5 : Fin 6) (x6 : Fin 6) : Fin 7 → ℤ := ![2*(x0.val : ℤ)-1, 2*(x1.val : ℤ)-1, 2*(x2.val : ℤ)-1, 2*(x3.val : ℤ)-5, 2*(x4.val : ℤ)-5, 2*(x5.val : ℤ)-5, 2*(x6.val : ℤ)-5]
def editedProfile08 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 6) (x4 : Fin 6) (x5 : Fin 6) (x6 : Fin 6) : Prop := editedPoly08 (editedS08 x0 x1 x2 x3 x4 x5 x6) = 8670

set_option maxRecDepth 8192 in
set_option maxHeartbeats 60000000 in
theorem editedProfile08_modular (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) : ∀ (x3 : Fin 6) (x4 : Fin 6) (x5 : Fin 6) (x6 : Fin 6),
    editedProfile08 x0 x1 x2 x3 x4 x5 x6 → ((1) * ((editedS08 x0 x1 x2 x3 x4 x5 x6) 0 * (editedS08 x0 x1 x2 x3 x4 x5 x6) 2) + (2) * ((editedS08 x0 x1 x2 x3 x4 x5 x6) 0 * (editedS08 x0 x1 x2 x3 x4 x5 x6) 3) + (2) * ((editedS08 x0 x1 x2 x3 x4 x5 x6) 0 * (editedS08 x0 x1 x2 x3 x4 x5 x6) 4) + (2) * ((editedS08 x0 x1 x2 x3 x4 x5 x6) 0 * (editedS08 x0 x1 x2 x3 x4 x5 x6) 5) + (2) * ((editedS08 x0 x1 x2 x3 x4 x5 x6) 0 * (editedS08 x0 x1 x2 x3 x4 x5 x6) 6) + (2) * ((editedS08 x0 x1 x2 x3 x4 x5 x6) 1 * (editedS08 x0 x1 x2 x3 x4 x5 x6) 2) + (1) * ((editedS08 x0 x1 x2 x3 x4 x5 x6) 1 * (editedS08 x0 x1 x2 x3 x4 x5 x6) 3) + (1) * ((editedS08 x0 x1 x2 x3 x4 x5 x6) 1 * (editedS08 x0 x1 x2 x3 x4 x5 x6) 4) + (1) * ((editedS08 x0 x1 x2 x3 x4 x5 x6) 1 * (editedS08 x0 x1 x2 x3 x4 x5 x6) 5) + (1) * ((editedS08 x0 x1 x2 x3 x4 x5 x6) 1 * (editedS08 x0 x1 x2 x3 x4 x5 x6) 6)) % 3 = 0 := by
  unfold editedProfile08
  fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem editedInverse08 : editedGram08 * groupedInverse editedLabel08 editedCoeff08 2890 =
    (57800 : ℤ) • (1 : ZMatrix 23) := by
  have h : ∀ i j : Fin 23, (editedGram08 * groupedInverse editedLabel08 editedCoeff08 2890) i j =
      ((57800 : ℤ) • (1 : ZMatrix 23)) i j := by
    intro i
    fin_cases i <;> decide +kernel
  ext i j
  exact h i j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem no_editedGram08 {A : ZMatrix 23} (hA : IsSign A) (hd : A.det ≠ 0)
    (hG : gram A = editedGram08) : False := by
  have h0 (j : Fin 23) := label_sum_domain (k := 1) editedLabel08 0 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h1 (j : Fin 23) := label_sum_domain (k := 1) editedLabel08 1 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h2 (j : Fin 23) := label_sum_domain (k := 1) editedLabel08 2 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h3 (j : Fin 23) := label_sum_domain (k := 5) editedLabel08 3 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h4 (j : Fin 23) := label_sum_domain (k := 5) editedLabel08 4 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h5 (j : Fin 23) := label_sum_domain (k := 5) editedLabel08 5 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h6 (j : Fin 23) := label_sum_domain (k := 5) editedLabel08 6 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  let x0 : Fin 23 → Fin 2 := fun j => Classical.choose (h0 j)
  let x1 : Fin 23 → Fin 2 := fun j => Classical.choose (h1 j)
  let x2 : Fin 23 → Fin 2 := fun j => Classical.choose (h2 j)
  let x3 : Fin 23 → Fin 6 := fun j => Classical.choose (h3 j)
  let x4 : Fin 23 → Fin 6 := fun j => Classical.choose (h4 j)
  let x5 : Fin 23 → Fin 6 := fun j => Classical.choose (h5 j)
  let x6 : Fin 23 → Fin 6 := fun j => Classical.choose (h6 j)
  have hx0 (j : Fin 23) : labelSum editedLabel08 (fun i => A i j) 0 = 2*((x0 j).val : ℤ)-1 := Classical.choose_spec (h0 j)
  have hx1 (j : Fin 23) : labelSum editedLabel08 (fun i => A i j) 1 = 2*((x1 j).val : ℤ)-1 := Classical.choose_spec (h1 j)
  have hx2 (j : Fin 23) : labelSum editedLabel08 (fun i => A i j) 2 = 2*((x2 j).val : ℤ)-1 := Classical.choose_spec (h2 j)
  have hx3 (j : Fin 23) : labelSum editedLabel08 (fun i => A i j) 3 = 2*((x3 j).val : ℤ)-5 := Classical.choose_spec (h3 j)
  have hx4 (j : Fin 23) : labelSum editedLabel08 (fun i => A i j) 4 = 2*((x4 j).val : ℤ)-5 := Classical.choose_spec (h4 j)
  have hx5 (j : Fin 23) : labelSum editedLabel08 (fun i => A i j) 5 = 2*((x5 j).val : ℤ)-5 := Classical.choose_spec (h5 j)
  have hx6 (j : Fin 23) : labelSum editedLabel08 (fun i => A i j) 6 = 2*((x6 j).val : ℤ)-5 := Classical.choose_spec (h6 j)
  have hp (j : Fin 23) : editedProfile08 (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) := by
    have he := grouped_profile_equation A editedLabel08 editedCoeff08 2890 hA hd (by rw [hG]; exact editedInverse08) j
    rw [editedQuad08_expansion] at he
    unfold editedPoly08 at he
    rw [hx0 j, hx1 j, hx2 j, hx3 j, hx4 j, hx5 j, hx6 j] at he
    exact he
  have hm0 := label_sum_moment A editedLabel08 0 2
  rw [hG] at hm0
  have hv0 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel08 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel08 k = 2), editedGram08 i k) = (-1 : ℤ) := by decide +kernel
  rw [hv0] at hm0
  have hm1 := label_sum_moment A editedLabel08 0 3
  rw [hG] at hm1
  have hv1 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel08 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel08 k = 3), editedGram08 i k) = (-5 : ℤ) := by decide +kernel
  rw [hv1] at hm1
  have hm2 := label_sum_moment A editedLabel08 0 4
  rw [hG] at hm2
  have hv2 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel08 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel08 k = 4), editedGram08 i k) = (-5 : ℤ) := by decide +kernel
  rw [hv2] at hm2
  have hm3 := label_sum_moment A editedLabel08 0 5
  rw [hG] at hm3
  have hv3 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel08 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel08 k = 5), editedGram08 i k) = (-5 : ℤ) := by decide +kernel
  rw [hv3] at hm3
  have hm4 := label_sum_moment A editedLabel08 0 6
  rw [hG] at hm4
  have hv4 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel08 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel08 k = 6), editedGram08 i k) = (-5 : ℤ) := by decide +kernel
  rw [hv4] at hm4
  have hm5 := label_sum_moment A editedLabel08 1 2
  rw [hG] at hm5
  have hv5 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel08 i = 1),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel08 k = 2), editedGram08 i k) = (-1 : ℤ) := by decide +kernel
  rw [hv5] at hm5
  have hm6 := label_sum_moment A editedLabel08 1 3
  rw [hG] at hm6
  have hv6 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel08 i = 1),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel08 k = 3), editedGram08 i k) = (-5 : ℤ) := by decide +kernel
  rw [hv6] at hm6
  have hm7 := label_sum_moment A editedLabel08 1 4
  rw [hG] at hm7
  have hv7 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel08 i = 1),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel08 k = 4), editedGram08 i k) = (-5 : ℤ) := by decide +kernel
  rw [hv7] at hm7
  have hm8 := label_sum_moment A editedLabel08 1 5
  rw [hG] at hm8
  have hv8 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel08 i = 1),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel08 k = 5), editedGram08 i k) = (-5 : ℤ) := by decide +kernel
  rw [hv8] at hm8
  have hm9 := label_sum_moment A editedLabel08 1 6
  rw [hG] at hm9
  have hv9 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel08 i = 1),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel08 k = 6), editedGram08 i k) = (15 : ℤ) := by decide +kernel
  rw [hv9] at hm9
  let f : Fin 23 → Fin 10 → ℤ := fun j => ![labelSum editedLabel08 (fun i => A i j) 0 * labelSum editedLabel08 (fun i => A i j) 2, labelSum editedLabel08 (fun i => A i j) 0 * labelSum editedLabel08 (fun i => A i j) 3, labelSum editedLabel08 (fun i => A i j) 0 * labelSum editedLabel08 (fun i => A i j) 4, labelSum editedLabel08 (fun i => A i j) 0 * labelSum editedLabel08 (fun i => A i j) 5, labelSum editedLabel08 (fun i => A i j) 0 * labelSum editedLabel08 (fun i => A i j) 6, labelSum editedLabel08 (fun i => A i j) 1 * labelSum editedLabel08 (fun i => A i j) 2, labelSum editedLabel08 (fun i => A i j) 1 * labelSum editedLabel08 (fun i => A i j) 3, labelSum editedLabel08 (fun i => A i j) 1 * labelSum editedLabel08 (fun i => A i j) 4, labelSum editedLabel08 (fun i => A i j) 1 * labelSum editedLabel08 (fun i => A i j) 5, labelSum editedLabel08 (fun i => A i j) 1 * labelSum editedLabel08 (fun i => A i j) 6]
  have hm : ∀ i : Fin 10, (∑ j, f j i) = (![-1, -5, -5, -5, -5, -1, -5, -5, -5, 15] : Fin 10 → ℤ) i := by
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
  apply modular_moment_obstruction (![1, 2, 2, 2, 2, 2, 1, 1, 1, 1] : Fin 10 → ℤ) (![-1, -5, -5, -5, -5, -1, -5, -5, -5, 15] : Fin 10 → ℤ) f hm
  · intro j
    have h := editedProfile08_modular (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (hp j)
    have hs : (∑ i : Fin 10, (![1, 2, 2, 2, 2, 2, 1, 1, 1, 1] : Fin 10 → ℤ) i * f j i) =
        (1) * (labelSum editedLabel08 (fun i => A i j) 0 * labelSum editedLabel08 (fun i => A i j) 2) + (2) * (labelSum editedLabel08 (fun i => A i j) 0 * labelSum editedLabel08 (fun i => A i j) 3) + (2) * (labelSum editedLabel08 (fun i => A i j) 0 * labelSum editedLabel08 (fun i => A i j) 4) + (2) * (labelSum editedLabel08 (fun i => A i j) 0 * labelSum editedLabel08 (fun i => A i j) 5) + (2) * (labelSum editedLabel08 (fun i => A i j) 0 * labelSum editedLabel08 (fun i => A i j) 6) + (2) * (labelSum editedLabel08 (fun i => A i j) 1 * labelSum editedLabel08 (fun i => A i j) 2) + (1) * (labelSum editedLabel08 (fun i => A i j) 1 * labelSum editedLabel08 (fun i => A i j) 3) + (1) * (labelSum editedLabel08 (fun i => A i j) 1 * labelSum editedLabel08 (fun i => A i j) 4) + (1) * (labelSum editedLabel08 (fun i => A i j) 1 * labelSum editedLabel08 (fun i => A i j) 5) + (1) * (labelSum editedLabel08 (fun i => A i j) 1 * labelSum editedLabel08 (fun i => A i j) 6) := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
      change ((1) * (labelSum editedLabel08 (fun i => A i j) 0 * labelSum editedLabel08 (fun i => A i j) 2) + ((2) * (labelSum editedLabel08 (fun i => A i j) 0 * labelSum editedLabel08 (fun i => A i j) 3) + ((2) * (labelSum editedLabel08 (fun i => A i j) 0 * labelSum editedLabel08 (fun i => A i j) 4) + ((2) * (labelSum editedLabel08 (fun i => A i j) 0 * labelSum editedLabel08 (fun i => A i j) 5) + ((2) * (labelSum editedLabel08 (fun i => A i j) 0 * labelSum editedLabel08 (fun i => A i j) 6) + ((2) * (labelSum editedLabel08 (fun i => A i j) 1 * labelSum editedLabel08 (fun i => A i j) 2) + ((1) * (labelSum editedLabel08 (fun i => A i j) 1 * labelSum editedLabel08 (fun i => A i j) 3) + ((1) * (labelSum editedLabel08 (fun i => A i j) 1 * labelSum editedLabel08 (fun i => A i j) 4) + ((1) * (labelSum editedLabel08 (fun i => A i j) 1 * labelSum editedLabel08 (fun i => A i j) 5) + ((1) * (labelSum editedLabel08 (fun i => A i j) 1 * labelSum editedLabel08 (fun i => A i j) 6) + 0)))))))))) = _
      ring
    rw [hs, hx0 j, hx1 j, hx2 j, hx3 j, hx4 j, hx5 j, hx6 j]
    exact h
  · norm_num [Fin.sum_univ_succ]

end Hadamard
