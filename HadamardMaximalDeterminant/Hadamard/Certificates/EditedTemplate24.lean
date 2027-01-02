module

public import Hadamard.Bounds.GroupedInverse
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- R16 representative 24: [1, 1, 1, 1, 1, 1, 2, 4, 11], edited block pair [0, 8].
def editedLabel24 : Fin 23 → Fin 10 := ![0, 2, 3, 4, 5, 6, 7, 7, 8, 8, 8, 8, 1, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9]
def editedCoeff24 : ZMatrix 10 := !![10930, 27150, -15750, -15750, -15750, -15750, -15750, -13500, -10500, -8110; 27150, 5430, -3150, -3150, -3150, -3150, -3150, -2700, -2100, 10860; -15750, -3150, 14930, -16275, -16275, -16275, -16275, -13950, -10850, -6300; -15750, -3150, -16275, 14930, -16275, -16275, -16275, -13950, -10850, -6300; -15750, -3150, -16275, -16275, 14930, -16275, -16275, -13950, -10850, -6300; -15750, -3150, -16275, -16275, -16275, 14930, -16275, -13950, -10850, -6300; -15750, -3150, -16275, -16275, -16275, -16275, 14930, -13950, -10850, -6300; -13500, -2700, -13950, -13950, -13950, -13950, -13950, 14790, -9300, -5400; -10500, -2100, -10850, -10850, -10850, -10850, -10850, -9300, 13570, -4200; -8110, 10860, -6300, -6300, -6300, -6300, -6300, -5400, -4200, 9238]
def editedBlock24 : ZMatrix 10 := !![3, 3, -1, -1, -1, -1, -1, -1, -1, -1; 3, 3, -1, -1, -1, -1, -1, -1, -1, 3; -1, -1, 3, -1, -1, -1, -1, -1, -1, -1; -1, -1, -1, 3, -1, -1, -1, -1, -1, -1; -1, -1, -1, -1, 3, -1, -1, -1, -1, -1; -1, -1, -1, -1, -1, 3, -1, -1, -1, -1; -1, -1, -1, -1, -1, -1, 3, -1, -1, -1; -1, -1, -1, -1, -1, -1, -1, 3, -1, -1; -1, -1, -1, -1, -1, -1, -1, -1, 3, -1; -1, 3, -1, -1, -1, -1, -1, -1, -1, 3]
def editedGram24 : ZMatrix 23 := Matrix.of fun i j =>
  if i = j then 23 else editedBlock24 (editedLabel24 i) (editedLabel24 j)

def editedPoly24 (s : Fin 10 → ℤ) : ℤ := (10930) * s 0 * s 0 + (54300) * s 0 * s 1 + (-31500) * s 0 * s 2 + (-31500) * s 0 * s 3 + (-31500) * s 0 * s 4 + (-31500) * s 0 * s 5 + (-31500) * s 0 * s 6 + (-27000) * s 0 * s 7 + (-21000) * s 0 * s 8 + (-16220) * s 0 * s 9 + (5430) * s 1 * s 1 + (-6300) * s 1 * s 2 + (-6300) * s 1 * s 3 + (-6300) * s 1 * s 4 + (-6300) * s 1 * s 5 + (-6300) * s 1 * s 6 + (-5400) * s 1 * s 7 + (-4200) * s 1 * s 8 + (21720) * s 1 * s 9 + (14930) * s 2 * s 2 + (-32550) * s 2 * s 3 + (-32550) * s 2 * s 4 + (-32550) * s 2 * s 5 + (-32550) * s 2 * s 6 + (-27900) * s 2 * s 7 + (-21700) * s 2 * s 8 + (-12600) * s 2 * s 9 + (14930) * s 3 * s 3 + (-32550) * s 3 * s 4 + (-32550) * s 3 * s 5 + (-32550) * s 3 * s 6 + (-27900) * s 3 * s 7 + (-21700) * s 3 * s 8 + (-12600) * s 3 * s 9 + (14930) * s 4 * s 4 + (-32550) * s 4 * s 5 + (-32550) * s 4 * s 6 + (-27900) * s 4 * s 7 + (-21700) * s 4 * s 8 + (-12600) * s 4 * s 9 + (14930) * s 5 * s 5 + (-32550) * s 5 * s 6 + (-27900) * s 5 * s 7 + (-21700) * s 5 * s 8 + (-12600) * s 5 * s 9 + (14930) * s 6 * s 6 + (-27900) * s 6 * s 7 + (-21700) * s 6 * s 8 + (-12600) * s 6 * s 9 + (14790) * s 7 * s 7 + (-18600) * s 7 * s 8 + (-10800) * s 7 * s 9 + (13570) * s 8 * s 8 + (-8400) * s 8 * s 9 + (9238) * s 9 * s 9

theorem editedQuad24_expansion (s : Fin 10 → ℤ) : groupedQuad editedCoeff24 s = editedPoly24 s := by
  simp only [groupedQuad, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (((10930) * s 0 * s 0 + ((27150) * s 0 * s 1 + ((-15750) * s 0 * s 2 + ((-15750) * s 0 * s 3 + ((-15750) * s 0 * s 4 + ((-15750) * s 0 * s 5 + ((-15750) * s 0 * s 6 + ((-13500) * s 0 * s 7 + ((-10500) * s 0 * s 8 + ((-8110) * s 0 * s 9 + 0)))))))))) + (((27150) * s 1 * s 0 + ((5430) * s 1 * s 1 + ((-3150) * s 1 * s 2 + ((-3150) * s 1 * s 3 + ((-3150) * s 1 * s 4 + ((-3150) * s 1 * s 5 + ((-3150) * s 1 * s 6 + ((-2700) * s 1 * s 7 + ((-2100) * s 1 * s 8 + ((10860) * s 1 * s 9 + 0)))))))))) + (((-15750) * s 2 * s 0 + ((-3150) * s 2 * s 1 + ((14930) * s 2 * s 2 + ((-16275) * s 2 * s 3 + ((-16275) * s 2 * s 4 + ((-16275) * s 2 * s 5 + ((-16275) * s 2 * s 6 + ((-13950) * s 2 * s 7 + ((-10850) * s 2 * s 8 + ((-6300) * s 2 * s 9 + 0)))))))))) + (((-15750) * s 3 * s 0 + ((-3150) * s 3 * s 1 + ((-16275) * s 3 * s 2 + ((14930) * s 3 * s 3 + ((-16275) * s 3 * s 4 + ((-16275) * s 3 * s 5 + ((-16275) * s 3 * s 6 + ((-13950) * s 3 * s 7 + ((-10850) * s 3 * s 8 + ((-6300) * s 3 * s 9 + 0)))))))))) + (((-15750) * s 4 * s 0 + ((-3150) * s 4 * s 1 + ((-16275) * s 4 * s 2 + ((-16275) * s 4 * s 3 + ((14930) * s 4 * s 4 + ((-16275) * s 4 * s 5 + ((-16275) * s 4 * s 6 + ((-13950) * s 4 * s 7 + ((-10850) * s 4 * s 8 + ((-6300) * s 4 * s 9 + 0)))))))))) + (((-15750) * s 5 * s 0 + ((-3150) * s 5 * s 1 + ((-16275) * s 5 * s 2 + ((-16275) * s 5 * s 3 + ((-16275) * s 5 * s 4 + ((14930) * s 5 * s 5 + ((-16275) * s 5 * s 6 + ((-13950) * s 5 * s 7 + ((-10850) * s 5 * s 8 + ((-6300) * s 5 * s 9 + 0)))))))))) + (((-15750) * s 6 * s 0 + ((-3150) * s 6 * s 1 + ((-16275) * s 6 * s 2 + ((-16275) * s 6 * s 3 + ((-16275) * s 6 * s 4 + ((-16275) * s 6 * s 5 + ((14930) * s 6 * s 6 + ((-13950) * s 6 * s 7 + ((-10850) * s 6 * s 8 + ((-6300) * s 6 * s 9 + 0)))))))))) + (((-13500) * s 7 * s 0 + ((-2700) * s 7 * s 1 + ((-13950) * s 7 * s 2 + ((-13950) * s 7 * s 3 + ((-13950) * s 7 * s 4 + ((-13950) * s 7 * s 5 + ((-13950) * s 7 * s 6 + ((14790) * s 7 * s 7 + ((-9300) * s 7 * s 8 + ((-5400) * s 7 * s 9 + 0)))))))))) + (((-10500) * s 8 * s 0 + ((-2100) * s 8 * s 1 + ((-10850) * s 8 * s 2 + ((-10850) * s 8 * s 3 + ((-10850) * s 8 * s 4 + ((-10850) * s 8 * s 5 + ((-10850) * s 8 * s 6 + ((-9300) * s 8 * s 7 + ((13570) * s 8 * s 8 + ((-4200) * s 8 * s 9 + 0)))))))))) + (((-8110) * s 9 * s 0 + ((10860) * s 9 * s 1 + ((-6300) * s 9 * s 2 + ((-6300) * s 9 * s 3 + ((-6300) * s 9 * s 4 + ((-6300) * s 9 * s 5 + ((-6300) * s 9 * s 6 + ((-5400) * s 9 * s 7 + ((-4200) * s 9 * s 8 + ((9238) * s 9 * s 9 + 0)))))))))) + 0)))))))))) = editedPoly24 s
  unfold editedPoly24
  ring

def editedS24 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 2) (x4 : Fin 2) (x5 : Fin 2) (x6 : Fin 2) (x7 : Fin 3) (x8 : Fin 5) (x9 : Fin 11) : Fin 10 → ℤ := ![2*(x0.val : ℤ)-1, 2*(x1.val : ℤ)-1, 2*(x2.val : ℤ)-1, 2*(x3.val : ℤ)-1, 2*(x4.val : ℤ)-1, 2*(x5.val : ℤ)-1, 2*(x6.val : ℤ)-1, 2*(x7.val : ℤ)-2, 2*(x8.val : ℤ)-4, 2*(x9.val : ℤ)-10]
def editedProfile24 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 2) (x4 : Fin 2) (x5 : Fin 2) (x6 : Fin 2) (x7 : Fin 3) (x8 : Fin 5) (x9 : Fin 11) : Prop := editedPoly24 (editedS24 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9) = 561690

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem editedProfile24_modular (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) : ∀ (x3 : Fin 2) (x4 : Fin 2) (x5 : Fin 2) (x6 : Fin 2) (x7 : Fin 3) (x8 : Fin 5) (x9 : Fin 11),
    editedProfile24 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 → ((1) * ((editedS24 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9) 0 * (editedS24 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9) 2) + (1) * ((editedS24 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9) 0 * (editedS24 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9) 3) + (1) * ((editedS24 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9) 0 * (editedS24 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9) 4) + (1) * ((editedS24 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9) 0 * (editedS24 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9) 5) + (1) * ((editedS24 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9) 0 * (editedS24 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9) 6)) % 3 = 0 := by
  unfold editedProfile24
  fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem editedInverse24 : editedGram24 * groupedInverse editedLabel24 editedCoeff24 187230 =
    (3744600 : ℤ) • (1 : ZMatrix 23) := by
  have h : ∀ i j : Fin 23, (editedGram24 * groupedInverse editedLabel24 editedCoeff24 187230) i j =
      ((3744600 : ℤ) • (1 : ZMatrix 23)) i j := by
    intro i
    fin_cases i <;> decide +kernel
  ext i j
  exact h i j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem no_editedGram24 {A : ZMatrix 23} (hA : IsSign A) (hd : A.det ≠ 0)
    (hG : gram A = editedGram24) : False := by
  have h0 (j : Fin 23) := label_sum_domain (k := 1) editedLabel24 0 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h1 (j : Fin 23) := label_sum_domain (k := 1) editedLabel24 1 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h2 (j : Fin 23) := label_sum_domain (k := 1) editedLabel24 2 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h3 (j : Fin 23) := label_sum_domain (k := 1) editedLabel24 3 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h4 (j : Fin 23) := label_sum_domain (k := 1) editedLabel24 4 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h5 (j : Fin 23) := label_sum_domain (k := 1) editedLabel24 5 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h6 (j : Fin 23) := label_sum_domain (k := 1) editedLabel24 6 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h7 (j : Fin 23) := label_sum_domain (k := 2) editedLabel24 7 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h8 (j : Fin 23) := label_sum_domain (k := 4) editedLabel24 8 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h9 (j : Fin 23) := label_sum_domain (k := 10) editedLabel24 9 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  let x0 : Fin 23 → Fin 2 := fun j => Classical.choose (h0 j)
  let x1 : Fin 23 → Fin 2 := fun j => Classical.choose (h1 j)
  let x2 : Fin 23 → Fin 2 := fun j => Classical.choose (h2 j)
  let x3 : Fin 23 → Fin 2 := fun j => Classical.choose (h3 j)
  let x4 : Fin 23 → Fin 2 := fun j => Classical.choose (h4 j)
  let x5 : Fin 23 → Fin 2 := fun j => Classical.choose (h5 j)
  let x6 : Fin 23 → Fin 2 := fun j => Classical.choose (h6 j)
  let x7 : Fin 23 → Fin 3 := fun j => Classical.choose (h7 j)
  let x8 : Fin 23 → Fin 5 := fun j => Classical.choose (h8 j)
  let x9 : Fin 23 → Fin 11 := fun j => Classical.choose (h9 j)
  have hx0 (j : Fin 23) : labelSum editedLabel24 (fun i => A i j) 0 = 2*((x0 j).val : ℤ)-1 := Classical.choose_spec (h0 j)
  have hx1 (j : Fin 23) : labelSum editedLabel24 (fun i => A i j) 1 = 2*((x1 j).val : ℤ)-1 := Classical.choose_spec (h1 j)
  have hx2 (j : Fin 23) : labelSum editedLabel24 (fun i => A i j) 2 = 2*((x2 j).val : ℤ)-1 := Classical.choose_spec (h2 j)
  have hx3 (j : Fin 23) : labelSum editedLabel24 (fun i => A i j) 3 = 2*((x3 j).val : ℤ)-1 := Classical.choose_spec (h3 j)
  have hx4 (j : Fin 23) : labelSum editedLabel24 (fun i => A i j) 4 = 2*((x4 j).val : ℤ)-1 := Classical.choose_spec (h4 j)
  have hx5 (j : Fin 23) : labelSum editedLabel24 (fun i => A i j) 5 = 2*((x5 j).val : ℤ)-1 := Classical.choose_spec (h5 j)
  have hx6 (j : Fin 23) : labelSum editedLabel24 (fun i => A i j) 6 = 2*((x6 j).val : ℤ)-1 := Classical.choose_spec (h6 j)
  have hx7 (j : Fin 23) : labelSum editedLabel24 (fun i => A i j) 7 = 2*((x7 j).val : ℤ)-2 := Classical.choose_spec (h7 j)
  have hx8 (j : Fin 23) : labelSum editedLabel24 (fun i => A i j) 8 = 2*((x8 j).val : ℤ)-4 := Classical.choose_spec (h8 j)
  have hx9 (j : Fin 23) : labelSum editedLabel24 (fun i => A i j) 9 = 2*((x9 j).val : ℤ)-10 := Classical.choose_spec (h9 j)
  have hp (j : Fin 23) : editedProfile24 (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (x7 j) (x8 j) (x9 j) := by
    have he := grouped_profile_equation A editedLabel24 editedCoeff24 187230 hA hd (by rw [hG]; exact editedInverse24) j
    rw [editedQuad24_expansion] at he
    unfold editedPoly24 at he
    rw [hx0 j, hx1 j, hx2 j, hx3 j, hx4 j, hx5 j, hx6 j, hx7 j, hx8 j, hx9 j] at he
    exact he
  have hm0 := label_sum_moment A editedLabel24 0 2
  rw [hG] at hm0
  have hv0 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel24 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel24 k = 2), editedGram24 i k) = (-1 : ℤ) := by decide +kernel
  rw [hv0] at hm0
  have hm1 := label_sum_moment A editedLabel24 0 3
  rw [hG] at hm1
  have hv1 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel24 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel24 k = 3), editedGram24 i k) = (-1 : ℤ) := by decide +kernel
  rw [hv1] at hm1
  have hm2 := label_sum_moment A editedLabel24 0 4
  rw [hG] at hm2
  have hv2 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel24 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel24 k = 4), editedGram24 i k) = (-1 : ℤ) := by decide +kernel
  rw [hv2] at hm2
  have hm3 := label_sum_moment A editedLabel24 0 5
  rw [hG] at hm3
  have hv3 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel24 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel24 k = 5), editedGram24 i k) = (-1 : ℤ) := by decide +kernel
  rw [hv3] at hm3
  have hm4 := label_sum_moment A editedLabel24 0 6
  rw [hG] at hm4
  have hv4 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel24 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel24 k = 6), editedGram24 i k) = (-1 : ℤ) := by decide +kernel
  rw [hv4] at hm4
  let f : Fin 23 → Fin 5 → ℤ := fun j => ![labelSum editedLabel24 (fun i => A i j) 0 * labelSum editedLabel24 (fun i => A i j) 2, labelSum editedLabel24 (fun i => A i j) 0 * labelSum editedLabel24 (fun i => A i j) 3, labelSum editedLabel24 (fun i => A i j) 0 * labelSum editedLabel24 (fun i => A i j) 4, labelSum editedLabel24 (fun i => A i j) 0 * labelSum editedLabel24 (fun i => A i j) 5, labelSum editedLabel24 (fun i => A i j) 0 * labelSum editedLabel24 (fun i => A i j) 6]
  have hm : ∀ i : Fin 5, (∑ j, f j i) = (![-1, -1, -1, -1, -1] : Fin 5 → ℤ) i := by
    intro i
    fin_cases i
    · exact hm0
    · exact hm1
    · exact hm2
    · exact hm3
    · exact hm4
  apply modular_moment_obstruction (![1, 1, 1, 1, 1] : Fin 5 → ℤ) (![-1, -1, -1, -1, -1] : Fin 5 → ℤ) f hm
  · intro j
    have h := editedProfile24_modular (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (x7 j) (x8 j) (x9 j) (hp j)
    have hs : (∑ i : Fin 5, (![1, 1, 1, 1, 1] : Fin 5 → ℤ) i * f j i) =
        (1) * (labelSum editedLabel24 (fun i => A i j) 0 * labelSum editedLabel24 (fun i => A i j) 2) + (1) * (labelSum editedLabel24 (fun i => A i j) 0 * labelSum editedLabel24 (fun i => A i j) 3) + (1) * (labelSum editedLabel24 (fun i => A i j) 0 * labelSum editedLabel24 (fun i => A i j) 4) + (1) * (labelSum editedLabel24 (fun i => A i j) 0 * labelSum editedLabel24 (fun i => A i j) 5) + (1) * (labelSum editedLabel24 (fun i => A i j) 0 * labelSum editedLabel24 (fun i => A i j) 6) := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
      change ((1) * (labelSum editedLabel24 (fun i => A i j) 0 * labelSum editedLabel24 (fun i => A i j) 2) + ((1) * (labelSum editedLabel24 (fun i => A i j) 0 * labelSum editedLabel24 (fun i => A i j) 3) + ((1) * (labelSum editedLabel24 (fun i => A i j) 0 * labelSum editedLabel24 (fun i => A i j) 4) + ((1) * (labelSum editedLabel24 (fun i => A i j) 0 * labelSum editedLabel24 (fun i => A i j) 5) + ((1) * (labelSum editedLabel24 (fun i => A i j) 0 * labelSum editedLabel24 (fun i => A i j) 6) + 0))))) = _
      ring
    rw [hs, hx0 j, hx2 j, hx3 j, hx4 j, hx5 j, hx6 j]
    exact h
  · norm_num [Fin.sum_univ_succ]

end Hadamard
