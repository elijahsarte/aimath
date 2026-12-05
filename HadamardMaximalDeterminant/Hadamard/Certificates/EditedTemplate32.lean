module

public import Hadamard.Bounds.GroupedInverse
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- R16 representative 32: [1, 1, 2, 2, 2, 2, 4, 9], edited block pair [2, 2].
def editedLabel32 : Fin 23 → Fin 9 := ![2, 3, 0, 1, 4, 4, 5, 5, 6, 6, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8]
def editedCoeff32 : ZMatrix 9 := !![98, -147, -147, -147, -126, -126, -126, -98, -63; -147, 98, -147, -147, -126, -126, -126, -98, -63; -147, -147, 98, -147, -126, -126, -126, -98, -63; -147, -147, -147, 98, -126, -126, -126, -98, -63; -126, -126, -126, -126, 102, -108, -108, -84, -54; -126, -126, -126, -126, -108, 102, -108, -84, -54; -126, -126, -126, -126, -108, -108, 102, -84, -54; -98, -98, -98, -98, -84, -84, -84, 98, -42; -63, -63, -63, -63, -54, -54, -54, -42, 78]
def editedBlock32 : ZMatrix 9 := !![3, -1, -1, -1, -1, -1, -1, -1, -1; -1, 3, -1, -1, -1, -1, -1, -1, -1; -1, -1, 3, -1, -1, -1, -1, -1, -1; -1, -1, -1, 3, -1, -1, -1, -1, -1; -1, -1, -1, -1, 3, -1, -1, -1, -1; -1, -1, -1, -1, -1, 3, -1, -1, -1; -1, -1, -1, -1, -1, -1, 3, -1, -1; -1, -1, -1, -1, -1, -1, -1, 3, -1; -1, -1, -1, -1, -1, -1, -1, -1, 3]
def editedGram32 : ZMatrix 23 := Matrix.of fun i j =>
  if i = j then 23 else editedBlock32 (editedLabel32 i) (editedLabel32 j)

def editedPoly32 (s : Fin 9 → ℤ) : ℤ := (98) * s 0 * s 0 + (-294) * s 0 * s 1 + (-294) * s 0 * s 2 + (-294) * s 0 * s 3 + (-252) * s 0 * s 4 + (-252) * s 0 * s 5 + (-252) * s 0 * s 6 + (-196) * s 0 * s 7 + (-126) * s 0 * s 8 + (98) * s 1 * s 1 + (-294) * s 1 * s 2 + (-294) * s 1 * s 3 + (-252) * s 1 * s 4 + (-252) * s 1 * s 5 + (-252) * s 1 * s 6 + (-196) * s 1 * s 7 + (-126) * s 1 * s 8 + (98) * s 2 * s 2 + (-294) * s 2 * s 3 + (-252) * s 2 * s 4 + (-252) * s 2 * s 5 + (-252) * s 2 * s 6 + (-196) * s 2 * s 7 + (-126) * s 2 * s 8 + (98) * s 3 * s 3 + (-252) * s 3 * s 4 + (-252) * s 3 * s 5 + (-252) * s 3 * s 6 + (-196) * s 3 * s 7 + (-126) * s 3 * s 8 + (102) * s 4 * s 4 + (-216) * s 4 * s 5 + (-216) * s 4 * s 6 + (-168) * s 4 * s 7 + (-108) * s 4 * s 8 + (102) * s 5 * s 5 + (-216) * s 5 * s 6 + (-168) * s 5 * s 7 + (-108) * s 5 * s 8 + (102) * s 6 * s 6 + (-168) * s 6 * s 7 + (-108) * s 6 * s 8 + (98) * s 7 * s 7 + (-84) * s 7 * s 8 + (78) * s 8 * s 8

theorem editedQuad32_expansion (s : Fin 9 → ℤ) : groupedQuad editedCoeff32 s = editedPoly32 s := by
  simp only [groupedQuad, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (((98) * s 0 * s 0 + ((-147) * s 0 * s 1 + ((-147) * s 0 * s 2 + ((-147) * s 0 * s 3 + ((-126) * s 0 * s 4 + ((-126) * s 0 * s 5 + ((-126) * s 0 * s 6 + ((-98) * s 0 * s 7 + ((-63) * s 0 * s 8 + 0))))))))) + (((-147) * s 1 * s 0 + ((98) * s 1 * s 1 + ((-147) * s 1 * s 2 + ((-147) * s 1 * s 3 + ((-126) * s 1 * s 4 + ((-126) * s 1 * s 5 + ((-126) * s 1 * s 6 + ((-98) * s 1 * s 7 + ((-63) * s 1 * s 8 + 0))))))))) + (((-147) * s 2 * s 0 + ((-147) * s 2 * s 1 + ((98) * s 2 * s 2 + ((-147) * s 2 * s 3 + ((-126) * s 2 * s 4 + ((-126) * s 2 * s 5 + ((-126) * s 2 * s 6 + ((-98) * s 2 * s 7 + ((-63) * s 2 * s 8 + 0))))))))) + (((-147) * s 3 * s 0 + ((-147) * s 3 * s 1 + ((-147) * s 3 * s 2 + ((98) * s 3 * s 3 + ((-126) * s 3 * s 4 + ((-126) * s 3 * s 5 + ((-126) * s 3 * s 6 + ((-98) * s 3 * s 7 + ((-63) * s 3 * s 8 + 0))))))))) + (((-126) * s 4 * s 0 + ((-126) * s 4 * s 1 + ((-126) * s 4 * s 2 + ((-126) * s 4 * s 3 + ((102) * s 4 * s 4 + ((-108) * s 4 * s 5 + ((-108) * s 4 * s 6 + ((-84) * s 4 * s 7 + ((-54) * s 4 * s 8 + 0))))))))) + (((-126) * s 5 * s 0 + ((-126) * s 5 * s 1 + ((-126) * s 5 * s 2 + ((-126) * s 5 * s 3 + ((-108) * s 5 * s 4 + ((102) * s 5 * s 5 + ((-108) * s 5 * s 6 + ((-84) * s 5 * s 7 + ((-54) * s 5 * s 8 + 0))))))))) + (((-126) * s 6 * s 0 + ((-126) * s 6 * s 1 + ((-126) * s 6 * s 2 + ((-126) * s 6 * s 3 + ((-108) * s 6 * s 4 + ((-108) * s 6 * s 5 + ((102) * s 6 * s 6 + ((-84) * s 6 * s 7 + ((-54) * s 6 * s 8 + 0))))))))) + (((-98) * s 7 * s 0 + ((-98) * s 7 * s 1 + ((-98) * s 7 * s 2 + ((-98) * s 7 * s 3 + ((-84) * s 7 * s 4 + ((-84) * s 7 * s 5 + ((-84) * s 7 * s 6 + ((98) * s 7 * s 7 + ((-42) * s 7 * s 8 + 0))))))))) + (((-63) * s 8 * s 0 + ((-63) * s 8 * s 1 + ((-63) * s 8 * s 2 + ((-63) * s 8 * s 3 + ((-54) * s 8 * s 4 + ((-54) * s 8 * s 5 + ((-54) * s 8 * s 6 + ((-42) * s 8 * s 7 + ((78) * s 8 * s 8 + 0))))))))) + 0))))))))) = editedPoly32 s
  unfold editedPoly32
  ring

def editedS32 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 2) (x4 : Fin 3) (x5 : Fin 3) (x6 : Fin 3) (x7 : Fin 5) (x8 : Fin 10) : Fin 9 → ℤ := ![2*(x0.val : ℤ)-1, 2*(x1.val : ℤ)-1, 2*(x2.val : ℤ)-1, 2*(x3.val : ℤ)-1, 2*(x4.val : ℤ)-2, 2*(x5.val : ℤ)-2, 2*(x6.val : ℤ)-2, 2*(x7.val : ℤ)-4, 2*(x8.val : ℤ)-9]
def editedProfile32 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 2) (x4 : Fin 3) (x5 : Fin 3) (x6 : Fin 3) (x7 : Fin 5) (x8 : Fin 10) : Prop := editedPoly32 (editedS32 x0 x1 x2 x3 x4 x5 x6 x7 x8) = 4410

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem editedProfile32_modular (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) : ∀ (x3 : Fin 2) (x4 : Fin 3) (x5 : Fin 3) (x6 : Fin 3) (x7 : Fin 5) (x8 : Fin 10),
    editedProfile32 x0 x1 x2 x3 x4 x5 x6 x7 x8 → ((2) * ((editedS32 x0 x1 x2 x3 x4 x5 x6 x7 x8) 0 * (editedS32 x0 x1 x2 x3 x4 x5 x6 x7 x8) 0) + (2) * ((editedS32 x0 x1 x2 x3 x4 x5 x6 x7 x8) 0 * (editedS32 x0 x1 x2 x3 x4 x5 x6 x7 x8) 1) + (2) * ((editedS32 x0 x1 x2 x3 x4 x5 x6 x7 x8) 0 * (editedS32 x0 x1 x2 x3 x4 x5 x6 x7 x8) 2) + (2) * ((editedS32 x0 x1 x2 x3 x4 x5 x6 x7 x8) 0 * (editedS32 x0 x1 x2 x3 x4 x5 x6 x7 x8) 3) + (1) * ((editedS32 x0 x1 x2 x3 x4 x5 x6 x7 x8) 0 * (editedS32 x0 x1 x2 x3 x4 x5 x6 x7 x8) 4)) % 3 = 0 := by
  unfold editedProfile32
  fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem editedInverse32 : editedGram32 * groupedInverse editedLabel32 editedCoeff32 1470 =
    (29400 : ℤ) • (1 : ZMatrix 23) := by
  have h : ∀ i j : Fin 23, (editedGram32 * groupedInverse editedLabel32 editedCoeff32 1470) i j =
      ((29400 : ℤ) • (1 : ZMatrix 23)) i j := by
    intro i
    fin_cases i <;> decide +kernel
  ext i j
  exact h i j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem no_editedGram32 {A : ZMatrix 23} (hA : IsSign A) (hd : A.det ≠ 0)
    (hG : gram A = editedGram32) : False := by
  have h0 (j : Fin 23) := label_sum_domain (k := 1) editedLabel32 0 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h1 (j : Fin 23) := label_sum_domain (k := 1) editedLabel32 1 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h2 (j : Fin 23) := label_sum_domain (k := 1) editedLabel32 2 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h3 (j : Fin 23) := label_sum_domain (k := 1) editedLabel32 3 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h4 (j : Fin 23) := label_sum_domain (k := 2) editedLabel32 4 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h5 (j : Fin 23) := label_sum_domain (k := 2) editedLabel32 5 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h6 (j : Fin 23) := label_sum_domain (k := 2) editedLabel32 6 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h7 (j : Fin 23) := label_sum_domain (k := 4) editedLabel32 7 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h8 (j : Fin 23) := label_sum_domain (k := 9) editedLabel32 8 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  let x0 : Fin 23 → Fin 2 := fun j => Classical.choose (h0 j)
  let x1 : Fin 23 → Fin 2 := fun j => Classical.choose (h1 j)
  let x2 : Fin 23 → Fin 2 := fun j => Classical.choose (h2 j)
  let x3 : Fin 23 → Fin 2 := fun j => Classical.choose (h3 j)
  let x4 : Fin 23 → Fin 3 := fun j => Classical.choose (h4 j)
  let x5 : Fin 23 → Fin 3 := fun j => Classical.choose (h5 j)
  let x6 : Fin 23 → Fin 3 := fun j => Classical.choose (h6 j)
  let x7 : Fin 23 → Fin 5 := fun j => Classical.choose (h7 j)
  let x8 : Fin 23 → Fin 10 := fun j => Classical.choose (h8 j)
  have hx0 (j : Fin 23) : labelSum editedLabel32 (fun i => A i j) 0 = 2*((x0 j).val : ℤ)-1 := Classical.choose_spec (h0 j)
  have hx1 (j : Fin 23) : labelSum editedLabel32 (fun i => A i j) 1 = 2*((x1 j).val : ℤ)-1 := Classical.choose_spec (h1 j)
  have hx2 (j : Fin 23) : labelSum editedLabel32 (fun i => A i j) 2 = 2*((x2 j).val : ℤ)-1 := Classical.choose_spec (h2 j)
  have hx3 (j : Fin 23) : labelSum editedLabel32 (fun i => A i j) 3 = 2*((x3 j).val : ℤ)-1 := Classical.choose_spec (h3 j)
  have hx4 (j : Fin 23) : labelSum editedLabel32 (fun i => A i j) 4 = 2*((x4 j).val : ℤ)-2 := Classical.choose_spec (h4 j)
  have hx5 (j : Fin 23) : labelSum editedLabel32 (fun i => A i j) 5 = 2*((x5 j).val : ℤ)-2 := Classical.choose_spec (h5 j)
  have hx6 (j : Fin 23) : labelSum editedLabel32 (fun i => A i j) 6 = 2*((x6 j).val : ℤ)-2 := Classical.choose_spec (h6 j)
  have hx7 (j : Fin 23) : labelSum editedLabel32 (fun i => A i j) 7 = 2*((x7 j).val : ℤ)-4 := Classical.choose_spec (h7 j)
  have hx8 (j : Fin 23) : labelSum editedLabel32 (fun i => A i j) 8 = 2*((x8 j).val : ℤ)-9 := Classical.choose_spec (h8 j)
  have hp (j : Fin 23) : editedProfile32 (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (x7 j) (x8 j) := by
    have he := grouped_profile_equation A editedLabel32 editedCoeff32 1470 hA hd (by rw [hG]; exact editedInverse32) j
    rw [editedQuad32_expansion] at he
    unfold editedPoly32 at he
    rw [hx0 j, hx1 j, hx2 j, hx3 j, hx4 j, hx5 j, hx6 j, hx7 j, hx8 j] at he
    exact he
  have hm0 := label_sum_moment A editedLabel32 0 0
  rw [hG] at hm0
  have hv0 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel32 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel32 k = 0), editedGram32 i k) = (23 : ℤ) := by decide +kernel
  rw [hv0] at hm0
  have hm1 := label_sum_moment A editedLabel32 0 1
  rw [hG] at hm1
  have hv1 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel32 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel32 k = 1), editedGram32 i k) = (-1 : ℤ) := by decide +kernel
  rw [hv1] at hm1
  have hm2 := label_sum_moment A editedLabel32 0 2
  rw [hG] at hm2
  have hv2 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel32 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel32 k = 2), editedGram32 i k) = (-1 : ℤ) := by decide +kernel
  rw [hv2] at hm2
  have hm3 := label_sum_moment A editedLabel32 0 3
  rw [hG] at hm3
  have hv3 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel32 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel32 k = 3), editedGram32 i k) = (-1 : ℤ) := by decide +kernel
  rw [hv3] at hm3
  have hm4 := label_sum_moment A editedLabel32 0 4
  rw [hG] at hm4
  have hv4 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel32 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel32 k = 4), editedGram32 i k) = (-2 : ℤ) := by decide +kernel
  rw [hv4] at hm4
  let f : Fin 23 → Fin 5 → ℤ := fun j => ![labelSum editedLabel32 (fun i => A i j) 0 * labelSum editedLabel32 (fun i => A i j) 0, labelSum editedLabel32 (fun i => A i j) 0 * labelSum editedLabel32 (fun i => A i j) 1, labelSum editedLabel32 (fun i => A i j) 0 * labelSum editedLabel32 (fun i => A i j) 2, labelSum editedLabel32 (fun i => A i j) 0 * labelSum editedLabel32 (fun i => A i j) 3, labelSum editedLabel32 (fun i => A i j) 0 * labelSum editedLabel32 (fun i => A i j) 4]
  have hm : ∀ i : Fin 5, (∑ j, f j i) = (![23, -1, -1, -1, -2] : Fin 5 → ℤ) i := by
    intro i
    fin_cases i
    · exact hm0
    · exact hm1
    · exact hm2
    · exact hm3
    · exact hm4
  apply modular_moment_obstruction (![2, 2, 2, 2, 1] : Fin 5 → ℤ) (![23, -1, -1, -1, -2] : Fin 5 → ℤ) f hm
  · intro j
    have h := editedProfile32_modular (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (x7 j) (x8 j) (hp j)
    have hs : (∑ i : Fin 5, (![2, 2, 2, 2, 1] : Fin 5 → ℤ) i * f j i) =
        (2) * (labelSum editedLabel32 (fun i => A i j) 0 * labelSum editedLabel32 (fun i => A i j) 0) + (2) * (labelSum editedLabel32 (fun i => A i j) 0 * labelSum editedLabel32 (fun i => A i j) 1) + (2) * (labelSum editedLabel32 (fun i => A i j) 0 * labelSum editedLabel32 (fun i => A i j) 2) + (2) * (labelSum editedLabel32 (fun i => A i j) 0 * labelSum editedLabel32 (fun i => A i j) 3) + (1) * (labelSum editedLabel32 (fun i => A i j) 0 * labelSum editedLabel32 (fun i => A i j) 4) := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
      change ((2) * (labelSum editedLabel32 (fun i => A i j) 0 * labelSum editedLabel32 (fun i => A i j) 0) + ((2) * (labelSum editedLabel32 (fun i => A i j) 0 * labelSum editedLabel32 (fun i => A i j) 1) + ((2) * (labelSum editedLabel32 (fun i => A i j) 0 * labelSum editedLabel32 (fun i => A i j) 2) + ((2) * (labelSum editedLabel32 (fun i => A i j) 0 * labelSum editedLabel32 (fun i => A i j) 3) + ((1) * (labelSum editedLabel32 (fun i => A i j) 0 * labelSum editedLabel32 (fun i => A i j) 4) + 0))))) = _
      ring
    rw [hs, hx0 j, hx1 j, hx2 j, hx3 j, hx4 j]
    exact h
  · norm_num [Fin.sum_univ_succ]

end Hadamard
