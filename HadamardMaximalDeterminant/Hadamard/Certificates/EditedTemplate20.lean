module

public import Hadamard.Bounds.GroupedInverse
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- R16 representative 20: [1, 2, 2, 2, 2, 5, 9], edited block pair [1, 1].
def editedLabel20 : Fin 23 → Fin 8 := ![2, 0, 1, 3, 3, 4, 4, 5, 5, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7]
def editedCoeff20 : ZMatrix 8 := !![980, -1225, -1225, -1050, -1050, -1050, -735, -525; -1225, 980, -1225, -1050, -1050, -1050, -735, -525; -1225, -1225, 980, -1050, -1050, -1050, -735, -525; -1050, -1050, -1050, 990, -900, -900, -630, -450; -1050, -1050, -1050, -900, 990, -900, -630, -450; -1050, -1050, -1050, -900, -900, 990, -630, -450; -735, -735, -735, -630, -630, -630, 882, -315; -525, -525, -525, -450, -450, -450, -315, 720]
def editedBlock20 : ZMatrix 8 := !![3, -1, -1, -1, -1, -1, -1, -1; -1, 3, -1, -1, -1, -1, -1, -1; -1, -1, 3, -1, -1, -1, -1, -1; -1, -1, -1, 3, -1, -1, -1, -1; -1, -1, -1, -1, 3, -1, -1, -1; -1, -1, -1, -1, -1, 3, -1, -1; -1, -1, -1, -1, -1, -1, 3, -1; -1, -1, -1, -1, -1, -1, -1, 3]
def editedGram20 : ZMatrix 23 := Matrix.of fun i j =>
  if i = j then 23 else editedBlock20 (editedLabel20 i) (editedLabel20 j)

def editedPoly20 (s : Fin 8 → ℤ) : ℤ := (980) * s 0 * s 0 + (-2450) * s 0 * s 1 + (-2450) * s 0 * s 2 + (-2100) * s 0 * s 3 + (-2100) * s 0 * s 4 + (-2100) * s 0 * s 5 + (-1470) * s 0 * s 6 + (-1050) * s 0 * s 7 + (980) * s 1 * s 1 + (-2450) * s 1 * s 2 + (-2100) * s 1 * s 3 + (-2100) * s 1 * s 4 + (-2100) * s 1 * s 5 + (-1470) * s 1 * s 6 + (-1050) * s 1 * s 7 + (980) * s 2 * s 2 + (-2100) * s 2 * s 3 + (-2100) * s 2 * s 4 + (-2100) * s 2 * s 5 + (-1470) * s 2 * s 6 + (-1050) * s 2 * s 7 + (990) * s 3 * s 3 + (-1800) * s 3 * s 4 + (-1800) * s 3 * s 5 + (-1260) * s 3 * s 6 + (-900) * s 3 * s 7 + (990) * s 4 * s 4 + (-1800) * s 4 * s 5 + (-1260) * s 4 * s 6 + (-900) * s 4 * s 7 + (990) * s 5 * s 5 + (-1260) * s 5 * s 6 + (-900) * s 5 * s 7 + (882) * s 6 * s 6 + (-630) * s 6 * s 7 + (720) * s 7 * s 7

theorem editedQuad20_expansion (s : Fin 8 → ℤ) : groupedQuad editedCoeff20 s = editedPoly20 s := by
  simp only [groupedQuad, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (((980) * s 0 * s 0 + ((-1225) * s 0 * s 1 + ((-1225) * s 0 * s 2 + ((-1050) * s 0 * s 3 + ((-1050) * s 0 * s 4 + ((-1050) * s 0 * s 5 + ((-735) * s 0 * s 6 + ((-525) * s 0 * s 7 + 0)))))))) + (((-1225) * s 1 * s 0 + ((980) * s 1 * s 1 + ((-1225) * s 1 * s 2 + ((-1050) * s 1 * s 3 + ((-1050) * s 1 * s 4 + ((-1050) * s 1 * s 5 + ((-735) * s 1 * s 6 + ((-525) * s 1 * s 7 + 0)))))))) + (((-1225) * s 2 * s 0 + ((-1225) * s 2 * s 1 + ((980) * s 2 * s 2 + ((-1050) * s 2 * s 3 + ((-1050) * s 2 * s 4 + ((-1050) * s 2 * s 5 + ((-735) * s 2 * s 6 + ((-525) * s 2 * s 7 + 0)))))))) + (((-1050) * s 3 * s 0 + ((-1050) * s 3 * s 1 + ((-1050) * s 3 * s 2 + ((990) * s 3 * s 3 + ((-900) * s 3 * s 4 + ((-900) * s 3 * s 5 + ((-630) * s 3 * s 6 + ((-450) * s 3 * s 7 + 0)))))))) + (((-1050) * s 4 * s 0 + ((-1050) * s 4 * s 1 + ((-1050) * s 4 * s 2 + ((-900) * s 4 * s 3 + ((990) * s 4 * s 4 + ((-900) * s 4 * s 5 + ((-630) * s 4 * s 6 + ((-450) * s 4 * s 7 + 0)))))))) + (((-1050) * s 5 * s 0 + ((-1050) * s 5 * s 1 + ((-1050) * s 5 * s 2 + ((-900) * s 5 * s 3 + ((-900) * s 5 * s 4 + ((990) * s 5 * s 5 + ((-630) * s 5 * s 6 + ((-450) * s 5 * s 7 + 0)))))))) + (((-735) * s 6 * s 0 + ((-735) * s 6 * s 1 + ((-735) * s 6 * s 2 + ((-630) * s 6 * s 3 + ((-630) * s 6 * s 4 + ((-630) * s 6 * s 5 + ((882) * s 6 * s 6 + ((-315) * s 6 * s 7 + 0)))))))) + (((-525) * s 7 * s 0 + ((-525) * s 7 * s 1 + ((-525) * s 7 * s 2 + ((-450) * s 7 * s 3 + ((-450) * s 7 * s 4 + ((-450) * s 7 * s 5 + ((-315) * s 7 * s 6 + ((720) * s 7 * s 7 + 0)))))))) + 0)))))))) = editedPoly20 s
  unfold editedPoly20
  ring

def editedS20 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 3) (x4 : Fin 3) (x5 : Fin 3) (x6 : Fin 6) (x7 : Fin 10) : Fin 8 → ℤ := ![2*(x0.val : ℤ)-1, 2*(x1.val : ℤ)-1, 2*(x2.val : ℤ)-1, 2*(x3.val : ℤ)-2, 2*(x4.val : ℤ)-2, 2*(x5.val : ℤ)-2, 2*(x6.val : ℤ)-5, 2*(x7.val : ℤ)-9]
def editedProfile20 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 3) (x4 : Fin 3) (x5 : Fin 3) (x6 : Fin 6) (x7 : Fin 10) : Prop := editedPoly20 (editedS20 x0 x1 x2 x3 x4 x5 x6 x7) = 39690

set_option maxRecDepth 8192 in
set_option maxHeartbeats 60000000 in
theorem editedProfile20_modular (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) : ∀ (x3 : Fin 3) (x4 : Fin 3) (x5 : Fin 3) (x6 : Fin 6) (x7 : Fin 10),
    editedProfile20 x0 x1 x2 x3 x4 x5 x6 x7 → ((2) * ((editedS20 x0 x1 x2 x3 x4 x5 x6 x7) 0 * (editedS20 x0 x1 x2 x3 x4 x5 x6 x7) 0) + (1) * ((editedS20 x0 x1 x2 x3 x4 x5 x6 x7) 0 * (editedS20 x0 x1 x2 x3 x4 x5 x6 x7) 6)) % 3 = 0 := by
  unfold editedProfile20
  fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem editedInverse20 : editedGram20 * groupedInverse editedLabel20 editedCoeff20 13230 =
    (264600 : ℤ) • (1 : ZMatrix 23) := by
  have h : ∀ i j : Fin 23, (editedGram20 * groupedInverse editedLabel20 editedCoeff20 13230) i j =
      ((264600 : ℤ) • (1 : ZMatrix 23)) i j := by
    intro i
    fin_cases i <;> decide +kernel
  ext i j
  exact h i j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem no_editedGram20 {A : ZMatrix 23} (hA : IsSign A) (hd : A.det ≠ 0)
    (hG : gram A = editedGram20) : False := by
  have h0 (j : Fin 23) := label_sum_domain (k := 1) editedLabel20 0 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h1 (j : Fin 23) := label_sum_domain (k := 1) editedLabel20 1 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h2 (j : Fin 23) := label_sum_domain (k := 1) editedLabel20 2 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h3 (j : Fin 23) := label_sum_domain (k := 2) editedLabel20 3 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h4 (j : Fin 23) := label_sum_domain (k := 2) editedLabel20 4 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h5 (j : Fin 23) := label_sum_domain (k := 2) editedLabel20 5 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h6 (j : Fin 23) := label_sum_domain (k := 5) editedLabel20 6 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h7 (j : Fin 23) := label_sum_domain (k := 9) editedLabel20 7 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  let x0 : Fin 23 → Fin 2 := fun j => Classical.choose (h0 j)
  let x1 : Fin 23 → Fin 2 := fun j => Classical.choose (h1 j)
  let x2 : Fin 23 → Fin 2 := fun j => Classical.choose (h2 j)
  let x3 : Fin 23 → Fin 3 := fun j => Classical.choose (h3 j)
  let x4 : Fin 23 → Fin 3 := fun j => Classical.choose (h4 j)
  let x5 : Fin 23 → Fin 3 := fun j => Classical.choose (h5 j)
  let x6 : Fin 23 → Fin 6 := fun j => Classical.choose (h6 j)
  let x7 : Fin 23 → Fin 10 := fun j => Classical.choose (h7 j)
  have hx0 (j : Fin 23) : labelSum editedLabel20 (fun i => A i j) 0 = 2*((x0 j).val : ℤ)-1 := Classical.choose_spec (h0 j)
  have hx1 (j : Fin 23) : labelSum editedLabel20 (fun i => A i j) 1 = 2*((x1 j).val : ℤ)-1 := Classical.choose_spec (h1 j)
  have hx2 (j : Fin 23) : labelSum editedLabel20 (fun i => A i j) 2 = 2*((x2 j).val : ℤ)-1 := Classical.choose_spec (h2 j)
  have hx3 (j : Fin 23) : labelSum editedLabel20 (fun i => A i j) 3 = 2*((x3 j).val : ℤ)-2 := Classical.choose_spec (h3 j)
  have hx4 (j : Fin 23) : labelSum editedLabel20 (fun i => A i j) 4 = 2*((x4 j).val : ℤ)-2 := Classical.choose_spec (h4 j)
  have hx5 (j : Fin 23) : labelSum editedLabel20 (fun i => A i j) 5 = 2*((x5 j).val : ℤ)-2 := Classical.choose_spec (h5 j)
  have hx6 (j : Fin 23) : labelSum editedLabel20 (fun i => A i j) 6 = 2*((x6 j).val : ℤ)-5 := Classical.choose_spec (h6 j)
  have hx7 (j : Fin 23) : labelSum editedLabel20 (fun i => A i j) 7 = 2*((x7 j).val : ℤ)-9 := Classical.choose_spec (h7 j)
  have hp (j : Fin 23) : editedProfile20 (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (x7 j) := by
    have he := grouped_profile_equation A editedLabel20 editedCoeff20 13230 hA hd (by rw [hG]; exact editedInverse20) j
    rw [editedQuad20_expansion] at he
    unfold editedPoly20 at he
    rw [hx0 j, hx1 j, hx2 j, hx3 j, hx4 j, hx5 j, hx6 j, hx7 j] at he
    exact he
  have hm0 := label_sum_moment A editedLabel20 0 0
  rw [hG] at hm0
  have hv0 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel20 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel20 k = 0), editedGram20 i k) = (23 : ℤ) := by decide +kernel
  rw [hv0] at hm0
  have hm1 := label_sum_moment A editedLabel20 0 6
  rw [hG] at hm1
  have hv1 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel20 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel20 k = 6), editedGram20 i k) = (-5 : ℤ) := by decide +kernel
  rw [hv1] at hm1
  let f : Fin 23 → Fin 2 → ℤ := fun j => ![labelSum editedLabel20 (fun i => A i j) 0 * labelSum editedLabel20 (fun i => A i j) 0, labelSum editedLabel20 (fun i => A i j) 0 * labelSum editedLabel20 (fun i => A i j) 6]
  have hm : ∀ i : Fin 2, (∑ j, f j i) = (![23, -5] : Fin 2 → ℤ) i := by
    intro i
    fin_cases i
    · exact hm0
    · exact hm1
  apply modular_moment_obstruction (![2, 1] : Fin 2 → ℤ) (![23, -5] : Fin 2 → ℤ) f hm
  · intro j
    have h := editedProfile20_modular (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (x7 j) (hp j)
    have hs : (∑ i : Fin 2, (![2, 1] : Fin 2 → ℤ) i * f j i) =
        (2) * (labelSum editedLabel20 (fun i => A i j) 0 * labelSum editedLabel20 (fun i => A i j) 0) + (1) * (labelSum editedLabel20 (fun i => A i j) 0 * labelSum editedLabel20 (fun i => A i j) 6) := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
      change ((2) * (labelSum editedLabel20 (fun i => A i j) 0 * labelSum editedLabel20 (fun i => A i j) 0) + ((1) * (labelSum editedLabel20 (fun i => A i j) 0 * labelSum editedLabel20 (fun i => A i j) 6) + 0)) = _
      ring
    rw [hs, hx0 j, hx6 j]
    exact h
  · norm_num [Fin.sum_univ_succ]

end Hadamard
