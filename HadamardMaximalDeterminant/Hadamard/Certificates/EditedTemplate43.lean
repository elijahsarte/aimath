module

public import Hadamard.Bounds.GroupedInverse
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- R16 representative 43: [1, 2, 2, 2, 2, 2, 3, 9], edited block pair [1, 1].
def editedLabel43 : Fin 23 → Fin 9 := ![2, 0, 1, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8]
def editedCoeff43 : ZMatrix 9 := !![119, -196, -196, -168, -168, -168, -168, -147, -84; -196, 119, -196, -168, -168, -168, -168, -147, -84; -196, -196, 119, -168, -168, -168, -168, -147, -84; -168, -168, -168, 126, -144, -144, -144, -126, -72; -168, -168, -168, -144, 126, -144, -144, -126, -72; -168, -168, -168, -144, -144, 126, -144, -126, -72; -168, -168, -168, -144, -144, -144, 126, -126, -72; -147, -147, -147, -126, -126, -126, -126, 126, -63; -84, -84, -84, -72, -72, -72, -72, -63, 99]
def editedBlock43 : ZMatrix 9 := !![3, -1, -1, -1, -1, -1, -1, -1, -1; -1, 3, -1, -1, -1, -1, -1, -1, -1; -1, -1, 3, -1, -1, -1, -1, -1, -1; -1, -1, -1, 3, -1, -1, -1, -1, -1; -1, -1, -1, -1, 3, -1, -1, -1, -1; -1, -1, -1, -1, -1, 3, -1, -1, -1; -1, -1, -1, -1, -1, -1, 3, -1, -1; -1, -1, -1, -1, -1, -1, -1, 3, -1; -1, -1, -1, -1, -1, -1, -1, -1, 3]
def editedGram43 : ZMatrix 23 := Matrix.of fun i j =>
  if i = j then 23 else editedBlock43 (editedLabel43 i) (editedLabel43 j)

def editedPoly43 (s : Fin 9 → ℤ) : ℤ := (119) * s 0 * s 0 + (-392) * s 0 * s 1 + (-392) * s 0 * s 2 + (-336) * s 0 * s 3 + (-336) * s 0 * s 4 + (-336) * s 0 * s 5 + (-336) * s 0 * s 6 + (-294) * s 0 * s 7 + (-168) * s 0 * s 8 + (119) * s 1 * s 1 + (-392) * s 1 * s 2 + (-336) * s 1 * s 3 + (-336) * s 1 * s 4 + (-336) * s 1 * s 5 + (-336) * s 1 * s 6 + (-294) * s 1 * s 7 + (-168) * s 1 * s 8 + (119) * s 2 * s 2 + (-336) * s 2 * s 3 + (-336) * s 2 * s 4 + (-336) * s 2 * s 5 + (-336) * s 2 * s 6 + (-294) * s 2 * s 7 + (-168) * s 2 * s 8 + (126) * s 3 * s 3 + (-288) * s 3 * s 4 + (-288) * s 3 * s 5 + (-288) * s 3 * s 6 + (-252) * s 3 * s 7 + (-144) * s 3 * s 8 + (126) * s 4 * s 4 + (-288) * s 4 * s 5 + (-288) * s 4 * s 6 + (-252) * s 4 * s 7 + (-144) * s 4 * s 8 + (126) * s 5 * s 5 + (-288) * s 5 * s 6 + (-252) * s 5 * s 7 + (-144) * s 5 * s 8 + (126) * s 6 * s 6 + (-252) * s 6 * s 7 + (-144) * s 6 * s 8 + (126) * s 7 * s 7 + (-126) * s 7 * s 8 + (99) * s 8 * s 8

theorem editedQuad43_expansion (s : Fin 9 → ℤ) : groupedQuad editedCoeff43 s = editedPoly43 s := by
  simp only [groupedQuad, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (((119) * s 0 * s 0 + ((-196) * s 0 * s 1 + ((-196) * s 0 * s 2 + ((-168) * s 0 * s 3 + ((-168) * s 0 * s 4 + ((-168) * s 0 * s 5 + ((-168) * s 0 * s 6 + ((-147) * s 0 * s 7 + ((-84) * s 0 * s 8 + 0))))))))) + (((-196) * s 1 * s 0 + ((119) * s 1 * s 1 + ((-196) * s 1 * s 2 + ((-168) * s 1 * s 3 + ((-168) * s 1 * s 4 + ((-168) * s 1 * s 5 + ((-168) * s 1 * s 6 + ((-147) * s 1 * s 7 + ((-84) * s 1 * s 8 + 0))))))))) + (((-196) * s 2 * s 0 + ((-196) * s 2 * s 1 + ((119) * s 2 * s 2 + ((-168) * s 2 * s 3 + ((-168) * s 2 * s 4 + ((-168) * s 2 * s 5 + ((-168) * s 2 * s 6 + ((-147) * s 2 * s 7 + ((-84) * s 2 * s 8 + 0))))))))) + (((-168) * s 3 * s 0 + ((-168) * s 3 * s 1 + ((-168) * s 3 * s 2 + ((126) * s 3 * s 3 + ((-144) * s 3 * s 4 + ((-144) * s 3 * s 5 + ((-144) * s 3 * s 6 + ((-126) * s 3 * s 7 + ((-72) * s 3 * s 8 + 0))))))))) + (((-168) * s 4 * s 0 + ((-168) * s 4 * s 1 + ((-168) * s 4 * s 2 + ((-144) * s 4 * s 3 + ((126) * s 4 * s 4 + ((-144) * s 4 * s 5 + ((-144) * s 4 * s 6 + ((-126) * s 4 * s 7 + ((-72) * s 4 * s 8 + 0))))))))) + (((-168) * s 5 * s 0 + ((-168) * s 5 * s 1 + ((-168) * s 5 * s 2 + ((-144) * s 5 * s 3 + ((-144) * s 5 * s 4 + ((126) * s 5 * s 5 + ((-144) * s 5 * s 6 + ((-126) * s 5 * s 7 + ((-72) * s 5 * s 8 + 0))))))))) + (((-168) * s 6 * s 0 + ((-168) * s 6 * s 1 + ((-168) * s 6 * s 2 + ((-144) * s 6 * s 3 + ((-144) * s 6 * s 4 + ((-144) * s 6 * s 5 + ((126) * s 6 * s 6 + ((-126) * s 6 * s 7 + ((-72) * s 6 * s 8 + 0))))))))) + (((-147) * s 7 * s 0 + ((-147) * s 7 * s 1 + ((-147) * s 7 * s 2 + ((-126) * s 7 * s 3 + ((-126) * s 7 * s 4 + ((-126) * s 7 * s 5 + ((-126) * s 7 * s 6 + ((126) * s 7 * s 7 + ((-63) * s 7 * s 8 + 0))))))))) + (((-84) * s 8 * s 0 + ((-84) * s 8 * s 1 + ((-84) * s 8 * s 2 + ((-72) * s 8 * s 3 + ((-72) * s 8 * s 4 + ((-72) * s 8 * s 5 + ((-72) * s 8 * s 6 + ((-63) * s 8 * s 7 + ((99) * s 8 * s 8 + 0))))))))) + 0))))))))) = _
  unfold editedPoly43
  ring

def editedS43 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 3) (x4 : Fin 3) (x5 : Fin 3) (x6 : Fin 3) (x7 : Fin 4) (x8 : Fin 10) : Fin 9 → ℤ := ![2*(x0.val : ℤ)-1, 2*(x1.val : ℤ)-1, 2*(x2.val : ℤ)-1, 2*(x3.val : ℤ)-2, 2*(x4.val : ℤ)-2, 2*(x5.val : ℤ)-2, 2*(x6.val : ℤ)-2, 2*(x7.val : ℤ)-3, 2*(x8.val : ℤ)-9]
def editedProfile43 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 3) (x4 : Fin 3) (x5 : Fin 3) (x6 : Fin 3) (x7 : Fin 4) (x8 : Fin 10) : Prop := editedPoly43 (editedS43 x0 x1 x2 x3 x4 x5 x6 x7 x8) = 5670

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem editedProfile43_modular (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 3) : ∀ (x4 : Fin 3) (x5 : Fin 3) (x6 : Fin 3) (x7 : Fin 4) (x8 : Fin 10),
    editedProfile43 x0 x1 x2 x3 x4 x5 x6 x7 x8 → ((2) * ((editedS43 x0 x1 x2 x3 x4 x5 x6 x7 x8) 0 * (editedS43 x0 x1 x2 x3 x4 x5 x6 x7 x8) 0) + (1) * ((editedS43 x0 x1 x2 x3 x4 x5 x6 x7 x8) 0 * (editedS43 x0 x1 x2 x3 x4 x5 x6 x7 x8) 3) + (1) * ((editedS43 x0 x1 x2 x3 x4 x5 x6 x7 x8) 0 * (editedS43 x0 x1 x2 x3 x4 x5 x6 x7 x8) 4) + (1) * ((editedS43 x0 x1 x2 x3 x4 x5 x6 x7 x8) 0 * (editedS43 x0 x1 x2 x3 x4 x5 x6 x7 x8) 5) + (1) * ((editedS43 x0 x1 x2 x3 x4 x5 x6 x7 x8) 0 * (editedS43 x0 x1 x2 x3 x4 x5 x6 x7 x8) 6)) % 3 = 0 := by
  unfold editedProfile43
  fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;> fin_cases x3 <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem editedInverse43 : editedGram43 * groupedInverse editedLabel43 editedCoeff43 1890 =
    (37800 : ℤ) • (1 : ZMatrix 23) := by
  have h : ∀ i j : Fin 23, (editedGram43 * groupedInverse editedLabel43 editedCoeff43 1890) i j =
      ((37800 : ℤ) • (1 : ZMatrix 23)) i j := by
    intro i
    fin_cases i <;> decide +kernel
  ext i j
  exact h i j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem no_editedGram43 {A : ZMatrix 23} (hA : IsSign A) (hd : A.det ≠ 0)
    (hG : gram A = editedGram43) : False := by
  have h0 (j : Fin 23) := label_sum_domain (k := 1) editedLabel43 0 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h1 (j : Fin 23) := label_sum_domain (k := 1) editedLabel43 1 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h2 (j : Fin 23) := label_sum_domain (k := 1) editedLabel43 2 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h3 (j : Fin 23) := label_sum_domain (k := 2) editedLabel43 3 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h4 (j : Fin 23) := label_sum_domain (k := 2) editedLabel43 4 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h5 (j : Fin 23) := label_sum_domain (k := 2) editedLabel43 5 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h6 (j : Fin 23) := label_sum_domain (k := 2) editedLabel43 6 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h7 (j : Fin 23) := label_sum_domain (k := 3) editedLabel43 7 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h8 (j : Fin 23) := label_sum_domain (k := 9) editedLabel43 8 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  let x0 : Fin 23 → Fin 2 := fun j => Classical.choose (h0 j)
  let x1 : Fin 23 → Fin 2 := fun j => Classical.choose (h1 j)
  let x2 : Fin 23 → Fin 2 := fun j => Classical.choose (h2 j)
  let x3 : Fin 23 → Fin 3 := fun j => Classical.choose (h3 j)
  let x4 : Fin 23 → Fin 3 := fun j => Classical.choose (h4 j)
  let x5 : Fin 23 → Fin 3 := fun j => Classical.choose (h5 j)
  let x6 : Fin 23 → Fin 3 := fun j => Classical.choose (h6 j)
  let x7 : Fin 23 → Fin 4 := fun j => Classical.choose (h7 j)
  let x8 : Fin 23 → Fin 10 := fun j => Classical.choose (h8 j)
  have hx0 (j : Fin 23) : labelSum editedLabel43 (fun i => A i j) 0 = 2*((x0 j).val : ℤ)-1 := Classical.choose_spec (h0 j)
  have hx1 (j : Fin 23) : labelSum editedLabel43 (fun i => A i j) 1 = 2*((x1 j).val : ℤ)-1 := Classical.choose_spec (h1 j)
  have hx2 (j : Fin 23) : labelSum editedLabel43 (fun i => A i j) 2 = 2*((x2 j).val : ℤ)-1 := Classical.choose_spec (h2 j)
  have hx3 (j : Fin 23) : labelSum editedLabel43 (fun i => A i j) 3 = 2*((x3 j).val : ℤ)-2 := Classical.choose_spec (h3 j)
  have hx4 (j : Fin 23) : labelSum editedLabel43 (fun i => A i j) 4 = 2*((x4 j).val : ℤ)-2 := Classical.choose_spec (h4 j)
  have hx5 (j : Fin 23) : labelSum editedLabel43 (fun i => A i j) 5 = 2*((x5 j).val : ℤ)-2 := Classical.choose_spec (h5 j)
  have hx6 (j : Fin 23) : labelSum editedLabel43 (fun i => A i j) 6 = 2*((x6 j).val : ℤ)-2 := Classical.choose_spec (h6 j)
  have hx7 (j : Fin 23) : labelSum editedLabel43 (fun i => A i j) 7 = 2*((x7 j).val : ℤ)-3 := Classical.choose_spec (h7 j)
  have hx8 (j : Fin 23) : labelSum editedLabel43 (fun i => A i j) 8 = 2*((x8 j).val : ℤ)-9 := Classical.choose_spec (h8 j)
  have hp (j : Fin 23) : editedProfile43 (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (x7 j) (x8 j) := by
    have he := grouped_profile_equation A editedLabel43 editedCoeff43 1890 hA hd (by rw [hG]; exact editedInverse43) j
    rw [editedQuad43_expansion] at he
    unfold editedPoly43 at he
    rw [hx0 j, hx1 j, hx2 j, hx3 j, hx4 j, hx5 j, hx6 j, hx7 j, hx8 j] at he
    exact he
  have hm0 := label_sum_moment A editedLabel43 0 0
  rw [hG] at hm0
  have hv0 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel43 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel43 k = 0), editedGram43 i k) = (23 : ℤ) := by decide +kernel
  rw [hv0] at hm0
  have hm1 := label_sum_moment A editedLabel43 0 3
  rw [hG] at hm1
  have hv1 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel43 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel43 k = 3), editedGram43 i k) = (-2 : ℤ) := by decide +kernel
  rw [hv1] at hm1
  have hm2 := label_sum_moment A editedLabel43 0 4
  rw [hG] at hm2
  have hv2 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel43 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel43 k = 4), editedGram43 i k) = (-2 : ℤ) := by decide +kernel
  rw [hv2] at hm2
  have hm3 := label_sum_moment A editedLabel43 0 5
  rw [hG] at hm3
  have hv3 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel43 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel43 k = 5), editedGram43 i k) = (-2 : ℤ) := by decide +kernel
  rw [hv3] at hm3
  have hm4 := label_sum_moment A editedLabel43 0 6
  rw [hG] at hm4
  have hv4 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel43 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel43 k = 6), editedGram43 i k) = (-2 : ℤ) := by decide +kernel
  rw [hv4] at hm4
  let f : Fin 23 → Fin 5 → ℤ := fun j => ![labelSum editedLabel43 (fun i => A i j) 0 * labelSum editedLabel43 (fun i => A i j) 0, labelSum editedLabel43 (fun i => A i j) 0 * labelSum editedLabel43 (fun i => A i j) 3, labelSum editedLabel43 (fun i => A i j) 0 * labelSum editedLabel43 (fun i => A i j) 4, labelSum editedLabel43 (fun i => A i j) 0 * labelSum editedLabel43 (fun i => A i j) 5, labelSum editedLabel43 (fun i => A i j) 0 * labelSum editedLabel43 (fun i => A i j) 6]
  have hm : ∀ i : Fin 5, (∑ j, f j i) = (![23, -2, -2, -2, -2] : Fin 5 → ℤ) i := by
    intro i
    fin_cases i
    · exact hm0
    · exact hm1
    · exact hm2
    · exact hm3
    · exact hm4
  apply modular_moment_obstruction (![2, 1, 1, 1, 1] : Fin 5 → ℤ) (![23, -2, -2, -2, -2] : Fin 5 → ℤ) f hm
  · intro j
    have h := editedProfile43_modular (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (x7 j) (x8 j) (hp j)
    have hs : (∑ i : Fin 5, (![2, 1, 1, 1, 1] : Fin 5 → ℤ) i * f j i) =
        (2) * (labelSum editedLabel43 (fun i => A i j) 0 * labelSum editedLabel43 (fun i => A i j) 0) + (1) * (labelSum editedLabel43 (fun i => A i j) 0 * labelSum editedLabel43 (fun i => A i j) 3) + (1) * (labelSum editedLabel43 (fun i => A i j) 0 * labelSum editedLabel43 (fun i => A i j) 4) + (1) * (labelSum editedLabel43 (fun i => A i j) 0 * labelSum editedLabel43 (fun i => A i j) 5) + (1) * (labelSum editedLabel43 (fun i => A i j) 0 * labelSum editedLabel43 (fun i => A i j) 6) := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
      change ((2) * (labelSum editedLabel43 (fun i => A i j) 0 * labelSum editedLabel43 (fun i => A i j) 0) + ((1) * (labelSum editedLabel43 (fun i => A i j) 0 * labelSum editedLabel43 (fun i => A i j) 3) + ((1) * (labelSum editedLabel43 (fun i => A i j) 0 * labelSum editedLabel43 (fun i => A i j) 4) + ((1) * (labelSum editedLabel43 (fun i => A i j) 0 * labelSum editedLabel43 (fun i => A i j) 5) + ((1) * (labelSum editedLabel43 (fun i => A i j) 0 * labelSum editedLabel43 (fun i => A i j) 6) + 0))))) = _
      ring
    rw [hs, hx0 j, hx3 j, hx4 j, hx5 j, hx6 j]
    exact h
  · norm_num [Fin.sum_univ_succ]

end Hadamard
