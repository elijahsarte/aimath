module

public import Hadamard.Bounds.GroupedInverse
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- R16 representative 25: [1, 1, 2, 4, 5, 5, 5], edited block pair [0, 2].
def editedLabel25 : Fin 23 → Fin 8 := ![0, 2, 1, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7]
def editedCoeff25 : ZMatrix 8 := !![-20, 7050, -1875, -3050, -1250, -1125, -1125, -1125; 7050, 30, -1350, 2850, -900, -810, -810, -810; -1875, -1350, 1880, -2100, -1550, -1395, -1395, -1395; -3050, 2850, -2100, 1630, -1400, -1260, -1260, -1260; -1250, -900, -1550, -1400, 1770, -930, -930, -930; -1125, -810, -1395, -1260, -930, 1686, -837, -837; -1125, -810, -1395, -1260, -930, -837, 1686, -837; -1125, -810, -1395, -1260, -930, -837, -837, 1686]
def editedBlock25 : ZMatrix 8 := !![3, 7, -1, -1, -1, -1, -1, -1; 7, 3, -1, 3, -1, -1, -1, -1; -1, -1, 3, -1, -1, -1, -1, -1; -1, 3, -1, 3, -1, -1, -1, -1; -1, -1, -1, -1, 3, -1, -1, -1; -1, -1, -1, -1, -1, 3, -1, -1; -1, -1, -1, -1, -1, -1, 3, -1; -1, -1, -1, -1, -1, -1, -1, 3]
def editedGram25 : ZMatrix 23 := Matrix.of fun i j =>
  if i = j then 23 else editedBlock25 (editedLabel25 i) (editedLabel25 j)

def editedPoly25 (s : Fin 8 → ℤ) : ℤ := (-20) * s 0 * s 0 + (14100) * s 0 * s 1 + (-3750) * s 0 * s 2 + (-6100) * s 0 * s 3 + (-2500) * s 0 * s 4 + (-2250) * s 0 * s 5 + (-2250) * s 0 * s 6 + (-2250) * s 0 * s 7 + (30) * s 1 * s 1 + (-2700) * s 1 * s 2 + (5700) * s 1 * s 3 + (-1800) * s 1 * s 4 + (-1620) * s 1 * s 5 + (-1620) * s 1 * s 6 + (-1620) * s 1 * s 7 + (1880) * s 2 * s 2 + (-4200) * s 2 * s 3 + (-3100) * s 2 * s 4 + (-2790) * s 2 * s 5 + (-2790) * s 2 * s 6 + (-2790) * s 2 * s 7 + (1630) * s 3 * s 3 + (-2800) * s 3 * s 4 + (-2520) * s 3 * s 5 + (-2520) * s 3 * s 6 + (-2520) * s 3 * s 7 + (1770) * s 4 * s 4 + (-1860) * s 4 * s 5 + (-1860) * s 4 * s 6 + (-1860) * s 4 * s 7 + (1686) * s 5 * s 5 + (-1674) * s 5 * s 6 + (-1674) * s 5 * s 7 + (1686) * s 6 * s 6 + (-1674) * s 6 * s 7 + (1686) * s 7 * s 7

theorem editedQuad25_expansion (s : Fin 8 → ℤ) : groupedQuad editedCoeff25 s = editedPoly25 s := by
  simp only [groupedQuad, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (((-20) * s 0 * s 0 + ((7050) * s 0 * s 1 + ((-1875) * s 0 * s 2 + ((-3050) * s 0 * s 3 + ((-1250) * s 0 * s 4 + ((-1125) * s 0 * s 5 + ((-1125) * s 0 * s 6 + ((-1125) * s 0 * s 7 + 0)))))))) + (((7050) * s 1 * s 0 + ((30) * s 1 * s 1 + ((-1350) * s 1 * s 2 + ((2850) * s 1 * s 3 + ((-900) * s 1 * s 4 + ((-810) * s 1 * s 5 + ((-810) * s 1 * s 6 + ((-810) * s 1 * s 7 + 0)))))))) + (((-1875) * s 2 * s 0 + ((-1350) * s 2 * s 1 + ((1880) * s 2 * s 2 + ((-2100) * s 2 * s 3 + ((-1550) * s 2 * s 4 + ((-1395) * s 2 * s 5 + ((-1395) * s 2 * s 6 + ((-1395) * s 2 * s 7 + 0)))))))) + (((-3050) * s 3 * s 0 + ((2850) * s 3 * s 1 + ((-2100) * s 3 * s 2 + ((1630) * s 3 * s 3 + ((-1400) * s 3 * s 4 + ((-1260) * s 3 * s 5 + ((-1260) * s 3 * s 6 + ((-1260) * s 3 * s 7 + 0)))))))) + (((-1250) * s 4 * s 0 + ((-900) * s 4 * s 1 + ((-1550) * s 4 * s 2 + ((-1400) * s 4 * s 3 + ((1770) * s 4 * s 4 + ((-930) * s 4 * s 5 + ((-930) * s 4 * s 6 + ((-930) * s 4 * s 7 + 0)))))))) + (((-1125) * s 5 * s 0 + ((-810) * s 5 * s 1 + ((-1395) * s 5 * s 2 + ((-1260) * s 5 * s 3 + ((-930) * s 5 * s 4 + ((1686) * s 5 * s 5 + ((-837) * s 5 * s 6 + ((-837) * s 5 * s 7 + 0)))))))) + (((-1125) * s 6 * s 0 + ((-810) * s 6 * s 1 + ((-1395) * s 6 * s 2 + ((-1260) * s 6 * s 3 + ((-930) * s 6 * s 4 + ((-837) * s 6 * s 5 + ((1686) * s 6 * s 6 + ((-837) * s 6 * s 7 + 0)))))))) + (((-1125) * s 7 * s 0 + ((-810) * s 7 * s 1 + ((-1395) * s 7 * s 2 + ((-1260) * s 7 * s 3 + ((-930) * s 7 * s 4 + ((-837) * s 7 * s 5 + ((-837) * s 7 * s 6 + ((1686) * s 7 * s 7 + 0)))))))) + 0)))))))) = editedPoly25 s
  unfold editedPoly25
  ring

def editedS25 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 2) (x4 : Fin 5) (x5 : Fin 6) (x6 : Fin 6) (x7 : Fin 6) : Fin 8 → ℤ := ![2*(x0.val : ℤ)-1, 2*(x1.val : ℤ)-1, 2*(x2.val : ℤ)-1, 2*(x3.val : ℤ)-1, 2*(x4.val : ℤ)-4, 2*(x5.val : ℤ)-5, 2*(x6.val : ℤ)-5, 2*(x7.val : ℤ)-5]
def editedProfile25 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 2) (x4 : Fin 5) (x5 : Fin 6) (x6 : Fin 6) (x7 : Fin 6) : Prop := editedPoly25 (editedS25 x0 x1 x2 x3 x4 x5 x6 x7) = 75690

set_option maxRecDepth 8192 in
set_option maxHeartbeats 60000000 in
theorem editedProfile25_modular (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) : ∀ (x3 : Fin 2) (x4 : Fin 5) (x5 : Fin 6) (x6 : Fin 6) (x7 : Fin 6),
    editedProfile25 x0 x1 x2 x3 x4 x5 x6 x7 → ((2) * ((editedS25 x0 x1 x2 x3 x4 x5 x6 x7) 0 * (editedS25 x0 x1 x2 x3 x4 x5 x6 x7) 1) + (2) * ((editedS25 x0 x1 x2 x3 x4 x5 x6 x7) 0 * (editedS25 x0 x1 x2 x3 x4 x5 x6 x7) 2) + (1) * ((editedS25 x0 x1 x2 x3 x4 x5 x6 x7) 0 * (editedS25 x0 x1 x2 x3 x4 x5 x6 x7) 4) + (1) * ((editedS25 x0 x1 x2 x3 x4 x5 x6 x7) 0 * (editedS25 x0 x1 x2 x3 x4 x5 x6 x7) 5) + (1) * ((editedS25 x0 x1 x2 x3 x4 x5 x6 x7) 0 * (editedS25 x0 x1 x2 x3 x4 x5 x6 x7) 6) + (1) * ((editedS25 x0 x1 x2 x3 x4 x5 x6 x7) 0 * (editedS25 x0 x1 x2 x3 x4 x5 x6 x7) 7)) % 3 = 0 := by
  unfold editedProfile25
  fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem editedInverse25 : editedGram25 * groupedInverse editedLabel25 editedCoeff25 25230 =
    (504600 : ℤ) • (1 : ZMatrix 23) := by
  have h : ∀ i j : Fin 23, (editedGram25 * groupedInverse editedLabel25 editedCoeff25 25230) i j =
      ((504600 : ℤ) • (1 : ZMatrix 23)) i j := by
    intro i
    fin_cases i <;> decide +kernel
  ext i j
  exact h i j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem no_editedGram25 {A : ZMatrix 23} (hA : IsSign A) (hd : A.det ≠ 0)
    (hG : gram A = editedGram25) : False := by
  have h0 (j : Fin 23) := label_sum_domain (k := 1) editedLabel25 0 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h1 (j : Fin 23) := label_sum_domain (k := 1) editedLabel25 1 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h2 (j : Fin 23) := label_sum_domain (k := 1) editedLabel25 2 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h3 (j : Fin 23) := label_sum_domain (k := 1) editedLabel25 3 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h4 (j : Fin 23) := label_sum_domain (k := 4) editedLabel25 4 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h5 (j : Fin 23) := label_sum_domain (k := 5) editedLabel25 5 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h6 (j : Fin 23) := label_sum_domain (k := 5) editedLabel25 6 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h7 (j : Fin 23) := label_sum_domain (k := 5) editedLabel25 7 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  let x0 : Fin 23 → Fin 2 := fun j => Classical.choose (h0 j)
  let x1 : Fin 23 → Fin 2 := fun j => Classical.choose (h1 j)
  let x2 : Fin 23 → Fin 2 := fun j => Classical.choose (h2 j)
  let x3 : Fin 23 → Fin 2 := fun j => Classical.choose (h3 j)
  let x4 : Fin 23 → Fin 5 := fun j => Classical.choose (h4 j)
  let x5 : Fin 23 → Fin 6 := fun j => Classical.choose (h5 j)
  let x6 : Fin 23 → Fin 6 := fun j => Classical.choose (h6 j)
  let x7 : Fin 23 → Fin 6 := fun j => Classical.choose (h7 j)
  have hx0 (j : Fin 23) : labelSum editedLabel25 (fun i => A i j) 0 = 2*((x0 j).val : ℤ)-1 := Classical.choose_spec (h0 j)
  have hx1 (j : Fin 23) : labelSum editedLabel25 (fun i => A i j) 1 = 2*((x1 j).val : ℤ)-1 := Classical.choose_spec (h1 j)
  have hx2 (j : Fin 23) : labelSum editedLabel25 (fun i => A i j) 2 = 2*((x2 j).val : ℤ)-1 := Classical.choose_spec (h2 j)
  have hx3 (j : Fin 23) : labelSum editedLabel25 (fun i => A i j) 3 = 2*((x3 j).val : ℤ)-1 := Classical.choose_spec (h3 j)
  have hx4 (j : Fin 23) : labelSum editedLabel25 (fun i => A i j) 4 = 2*((x4 j).val : ℤ)-4 := Classical.choose_spec (h4 j)
  have hx5 (j : Fin 23) : labelSum editedLabel25 (fun i => A i j) 5 = 2*((x5 j).val : ℤ)-5 := Classical.choose_spec (h5 j)
  have hx6 (j : Fin 23) : labelSum editedLabel25 (fun i => A i j) 6 = 2*((x6 j).val : ℤ)-5 := Classical.choose_spec (h6 j)
  have hx7 (j : Fin 23) : labelSum editedLabel25 (fun i => A i j) 7 = 2*((x7 j).val : ℤ)-5 := Classical.choose_spec (h7 j)
  have hp (j : Fin 23) : editedProfile25 (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (x7 j) := by
    have he := grouped_profile_equation A editedLabel25 editedCoeff25 25230 hA hd (by rw [hG]; exact editedInverse25) j
    rw [editedQuad25_expansion] at he
    unfold editedPoly25 at he
    rw [hx0 j, hx1 j, hx2 j, hx3 j, hx4 j, hx5 j, hx6 j, hx7 j] at he
    exact he
  have hm0 := label_sum_moment A editedLabel25 0 1
  rw [hG] at hm0
  have hv0 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel25 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel25 k = 1), editedGram25 i k) = (7 : ℤ) := by decide +kernel
  rw [hv0] at hm0
  have hm1 := label_sum_moment A editedLabel25 0 2
  rw [hG] at hm1
  have hv1 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel25 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel25 k = 2), editedGram25 i k) = (-1 : ℤ) := by decide +kernel
  rw [hv1] at hm1
  have hm2 := label_sum_moment A editedLabel25 0 4
  rw [hG] at hm2
  have hv2 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel25 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel25 k = 4), editedGram25 i k) = (-4 : ℤ) := by decide +kernel
  rw [hv2] at hm2
  have hm3 := label_sum_moment A editedLabel25 0 5
  rw [hG] at hm3
  have hv3 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel25 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel25 k = 5), editedGram25 i k) = (-5 : ℤ) := by decide +kernel
  rw [hv3] at hm3
  have hm4 := label_sum_moment A editedLabel25 0 6
  rw [hG] at hm4
  have hv4 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel25 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel25 k = 6), editedGram25 i k) = (-5 : ℤ) := by decide +kernel
  rw [hv4] at hm4
  have hm5 := label_sum_moment A editedLabel25 0 7
  rw [hG] at hm5
  have hv5 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel25 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel25 k = 7), editedGram25 i k) = (-5 : ℤ) := by decide +kernel
  rw [hv5] at hm5
  let f : Fin 23 → Fin 6 → ℤ := fun j => ![labelSum editedLabel25 (fun i => A i j) 0 * labelSum editedLabel25 (fun i => A i j) 1, labelSum editedLabel25 (fun i => A i j) 0 * labelSum editedLabel25 (fun i => A i j) 2, labelSum editedLabel25 (fun i => A i j) 0 * labelSum editedLabel25 (fun i => A i j) 4, labelSum editedLabel25 (fun i => A i j) 0 * labelSum editedLabel25 (fun i => A i j) 5, labelSum editedLabel25 (fun i => A i j) 0 * labelSum editedLabel25 (fun i => A i j) 6, labelSum editedLabel25 (fun i => A i j) 0 * labelSum editedLabel25 (fun i => A i j) 7]
  have hm : ∀ i : Fin 6, (∑ j, f j i) = (![7, -1, -4, -5, -5, -5] : Fin 6 → ℤ) i := by
    intro i
    fin_cases i
    · exact hm0
    · exact hm1
    · exact hm2
    · exact hm3
    · exact hm4
    · exact hm5
  apply modular_moment_obstruction (![2, 2, 1, 1, 1, 1] : Fin 6 → ℤ) (![7, -1, -4, -5, -5, -5] : Fin 6 → ℤ) f hm
  · intro j
    have h := editedProfile25_modular (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (x7 j) (hp j)
    have hs : (∑ i : Fin 6, (![2, 2, 1, 1, 1, 1] : Fin 6 → ℤ) i * f j i) =
        (2) * (labelSum editedLabel25 (fun i => A i j) 0 * labelSum editedLabel25 (fun i => A i j) 1) + (2) * (labelSum editedLabel25 (fun i => A i j) 0 * labelSum editedLabel25 (fun i => A i j) 2) + (1) * (labelSum editedLabel25 (fun i => A i j) 0 * labelSum editedLabel25 (fun i => A i j) 4) + (1) * (labelSum editedLabel25 (fun i => A i j) 0 * labelSum editedLabel25 (fun i => A i j) 5) + (1) * (labelSum editedLabel25 (fun i => A i j) 0 * labelSum editedLabel25 (fun i => A i j) 6) + (1) * (labelSum editedLabel25 (fun i => A i j) 0 * labelSum editedLabel25 (fun i => A i j) 7) := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
      change ((2) * (labelSum editedLabel25 (fun i => A i j) 0 * labelSum editedLabel25 (fun i => A i j) 1) + ((2) * (labelSum editedLabel25 (fun i => A i j) 0 * labelSum editedLabel25 (fun i => A i j) 2) + ((1) * (labelSum editedLabel25 (fun i => A i j) 0 * labelSum editedLabel25 (fun i => A i j) 4) + ((1) * (labelSum editedLabel25 (fun i => A i j) 0 * labelSum editedLabel25 (fun i => A i j) 5) + ((1) * (labelSum editedLabel25 (fun i => A i j) 0 * labelSum editedLabel25 (fun i => A i j) 6) + ((1) * (labelSum editedLabel25 (fun i => A i j) 0 * labelSum editedLabel25 (fun i => A i j) 7) + 0)))))) = _
      ring
    rw [hs, hx0 j, hx1 j, hx2 j, hx4 j, hx5 j, hx6 j, hx7 j]
    exact h
  · norm_num [Fin.sum_univ_succ]

end Hadamard
