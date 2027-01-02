module

public import Hadamard.Bounds.GroupedInverse
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- R16 representative 40: [1, 1, 1, 2, 3, 3, 5, 7], edited block pair [0, 3].
def editedLabel40 : Fin 23 → Fin 9 := ![0, 2, 3, 1, 4, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8]
def editedCoeff40 : ZMatrix 9 := !![-200, -18000, -8000, -8000, -5000, -6000, -6000, -4800, -4000; -18000, 0, -7200, -7200, 3600, -5400, -5400, -4320, -3600; -8000, -7200, 4000, -6800, -5600, -5100, -5100, -4080, -3400; -8000, -7200, -6800, 4000, -5600, -5100, -5100, -4080, -3400; -5000, 3600, -5600, -5600, 4600, -4200, -4200, -3360, -2800; -6000, -5400, -5100, -5100, -4200, 4275, -3825, -3060, -2550; -6000, -5400, -5100, -5100, -4200, -3825, 4275, -3060, -2550; -4800, -4320, -4080, -4080, -3360, -3060, -3060, 4032, -2040; -4000, -3600, -3400, -3400, -2800, -2550, -2550, -2040, 3700]
def editedBlock40 : ZMatrix 9 := !![3, -5, -1, -1, -1, -1, -1, -1, -1; -5, 3, -1, -1, 3, -1, -1, -1, -1; -1, -1, 3, -1, -1, -1, -1, -1, -1; -1, -1, -1, 3, -1, -1, -1, -1, -1; -1, 3, -1, -1, 3, -1, -1, -1, -1; -1, -1, -1, -1, -1, 3, -1, -1, -1; -1, -1, -1, -1, -1, -1, 3, -1, -1; -1, -1, -1, -1, -1, -1, -1, 3, -1; -1, -1, -1, -1, -1, -1, -1, -1, 3]
def editedGram40 : ZMatrix 23 := Matrix.of fun i j =>
  if i = j then 23 else editedBlock40 (editedLabel40 i) (editedLabel40 j)

def editedPoly40 (s : Fin 9 → ℤ) : ℤ := (-200) * s 0 * s 0 + (-36000) * s 0 * s 1 + (-16000) * s 0 * s 2 + (-16000) * s 0 * s 3 + (-10000) * s 0 * s 4 + (-12000) * s 0 * s 5 + (-12000) * s 0 * s 6 + (-9600) * s 0 * s 7 + (-8000) * s 0 * s 8 + (0) * s 1 * s 1 + (-14400) * s 1 * s 2 + (-14400) * s 1 * s 3 + (7200) * s 1 * s 4 + (-10800) * s 1 * s 5 + (-10800) * s 1 * s 6 + (-8640) * s 1 * s 7 + (-7200) * s 1 * s 8 + (4000) * s 2 * s 2 + (-13600) * s 2 * s 3 + (-11200) * s 2 * s 4 + (-10200) * s 2 * s 5 + (-10200) * s 2 * s 6 + (-8160) * s 2 * s 7 + (-6800) * s 2 * s 8 + (4000) * s 3 * s 3 + (-11200) * s 3 * s 4 + (-10200) * s 3 * s 5 + (-10200) * s 3 * s 6 + (-8160) * s 3 * s 7 + (-6800) * s 3 * s 8 + (4600) * s 4 * s 4 + (-8400) * s 4 * s 5 + (-8400) * s 4 * s 6 + (-6720) * s 4 * s 7 + (-5600) * s 4 * s 8 + (4275) * s 5 * s 5 + (-7650) * s 5 * s 6 + (-6120) * s 5 * s 7 + (-5100) * s 5 * s 8 + (4275) * s 6 * s 6 + (-6120) * s 6 * s 7 + (-5100) * s 6 * s 8 + (4032) * s 7 * s 7 + (-4080) * s 7 * s 8 + (3700) * s 8 * s 8

theorem editedQuad40_expansion (s : Fin 9 → ℤ) : groupedQuad editedCoeff40 s = editedPoly40 s := by
  simp only [groupedQuad, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (((-200) * s 0 * s 0 + ((-18000) * s 0 * s 1 + ((-8000) * s 0 * s 2 + ((-8000) * s 0 * s 3 + ((-5000) * s 0 * s 4 + ((-6000) * s 0 * s 5 + ((-6000) * s 0 * s 6 + ((-4800) * s 0 * s 7 + ((-4000) * s 0 * s 8 + 0))))))))) + (((-18000) * s 1 * s 0 + ((0) * s 1 * s 1 + ((-7200) * s 1 * s 2 + ((-7200) * s 1 * s 3 + ((3600) * s 1 * s 4 + ((-5400) * s 1 * s 5 + ((-5400) * s 1 * s 6 + ((-4320) * s 1 * s 7 + ((-3600) * s 1 * s 8 + 0))))))))) + (((-8000) * s 2 * s 0 + ((-7200) * s 2 * s 1 + ((4000) * s 2 * s 2 + ((-6800) * s 2 * s 3 + ((-5600) * s 2 * s 4 + ((-5100) * s 2 * s 5 + ((-5100) * s 2 * s 6 + ((-4080) * s 2 * s 7 + ((-3400) * s 2 * s 8 + 0))))))))) + (((-8000) * s 3 * s 0 + ((-7200) * s 3 * s 1 + ((-6800) * s 3 * s 2 + ((4000) * s 3 * s 3 + ((-5600) * s 3 * s 4 + ((-5100) * s 3 * s 5 + ((-5100) * s 3 * s 6 + ((-4080) * s 3 * s 7 + ((-3400) * s 3 * s 8 + 0))))))))) + (((-5000) * s 4 * s 0 + ((3600) * s 4 * s 1 + ((-5600) * s 4 * s 2 + ((-5600) * s 4 * s 3 + ((4600) * s 4 * s 4 + ((-4200) * s 4 * s 5 + ((-4200) * s 4 * s 6 + ((-3360) * s 4 * s 7 + ((-2800) * s 4 * s 8 + 0))))))))) + (((-6000) * s 5 * s 0 + ((-5400) * s 5 * s 1 + ((-5100) * s 5 * s 2 + ((-5100) * s 5 * s 3 + ((-4200) * s 5 * s 4 + ((4275) * s 5 * s 5 + ((-3825) * s 5 * s 6 + ((-3060) * s 5 * s 7 + ((-2550) * s 5 * s 8 + 0))))))))) + (((-6000) * s 6 * s 0 + ((-5400) * s 6 * s 1 + ((-5100) * s 6 * s 2 + ((-5100) * s 6 * s 3 + ((-4200) * s 6 * s 4 + ((-3825) * s 6 * s 5 + ((4275) * s 6 * s 6 + ((-3060) * s 6 * s 7 + ((-2550) * s 6 * s 8 + 0))))))))) + (((-4800) * s 7 * s 0 + ((-4320) * s 7 * s 1 + ((-4080) * s 7 * s 2 + ((-4080) * s 7 * s 3 + ((-3360) * s 7 * s 4 + ((-3060) * s 7 * s 5 + ((-3060) * s 7 * s 6 + ((4032) * s 7 * s 7 + ((-2040) * s 7 * s 8 + 0))))))))) + (((-4000) * s 8 * s 0 + ((-3600) * s 8 * s 1 + ((-3400) * s 8 * s 2 + ((-3400) * s 8 * s 3 + ((-2800) * s 8 * s 4 + ((-2550) * s 8 * s 5 + ((-2550) * s 8 * s 6 + ((-2040) * s 8 * s 7 + ((3700) * s 8 * s 8 + 0))))))))) + 0))))))))) = _
  unfold editedPoly40
  ring

def editedS40 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 2) (x4 : Fin 2) (x5 : Fin 4) (x6 : Fin 4) (x7 : Fin 6) (x8 : Fin 8) : Fin 9 → ℤ := ![2*(x0.val : ℤ)-1, 2*(x1.val : ℤ)-1, 2*(x2.val : ℤ)-1, 2*(x3.val : ℤ)-1, 2*(x4.val : ℤ)-1, 2*(x5.val : ℤ)-3, 2*(x6.val : ℤ)-3, 2*(x7.val : ℤ)-5, 2*(x8.val : ℤ)-7]
def editedProfile40 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 2) (x4 : Fin 2) (x5 : Fin 4) (x6 : Fin 4) (x7 : Fin 6) (x8 : Fin 8) : Prop := editedPoly40 (editedS40 x0 x1 x2 x3 x4 x5 x6 x7 x8) = 194400

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem editedProfile40_modular (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 2) : ∀ (x4 : Fin 2) (x5 : Fin 4) (x6 : Fin 4) (x7 : Fin 6) (x8 : Fin 8),
    editedProfile40 x0 x1 x2 x3 x4 x5 x6 x7 x8 → ((2) * ((editedS40 x0 x1 x2 x3 x4 x5 x6 x7 x8) 0 * (editedS40 x0 x1 x2 x3 x4 x5 x6 x7 x8) 0) + (1) * ((editedS40 x0 x1 x2 x3 x4 x5 x6 x7 x8) 0 * (editedS40 x0 x1 x2 x3 x4 x5 x6 x7 x8) 7)) % 3 = 0 := by
  unfold editedProfile40
  fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;> fin_cases x3 <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem editedInverse40 : editedGram40 * groupedInverse editedLabel40 editedCoeff40 64800 =
    (1296000 : ℤ) • (1 : ZMatrix 23) := by
  have h : ∀ i j : Fin 23, (editedGram40 * groupedInverse editedLabel40 editedCoeff40 64800) i j =
      ((1296000 : ℤ) • (1 : ZMatrix 23)) i j := by
    intro i
    fin_cases i <;> decide +kernel
  ext i j
  exact h i j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem no_editedGram40 {A : ZMatrix 23} (hA : IsSign A) (hd : A.det ≠ 0)
    (hG : gram A = editedGram40) : False := by
  have h0 (j : Fin 23) := label_sum_domain (k := 1) editedLabel40 0 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h1 (j : Fin 23) := label_sum_domain (k := 1) editedLabel40 1 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h2 (j : Fin 23) := label_sum_domain (k := 1) editedLabel40 2 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h3 (j : Fin 23) := label_sum_domain (k := 1) editedLabel40 3 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h4 (j : Fin 23) := label_sum_domain (k := 1) editedLabel40 4 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h5 (j : Fin 23) := label_sum_domain (k := 3) editedLabel40 5 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h6 (j : Fin 23) := label_sum_domain (k := 3) editedLabel40 6 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h7 (j : Fin 23) := label_sum_domain (k := 5) editedLabel40 7 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h8 (j : Fin 23) := label_sum_domain (k := 7) editedLabel40 8 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  let x0 : Fin 23 → Fin 2 := fun j => Classical.choose (h0 j)
  let x1 : Fin 23 → Fin 2 := fun j => Classical.choose (h1 j)
  let x2 : Fin 23 → Fin 2 := fun j => Classical.choose (h2 j)
  let x3 : Fin 23 → Fin 2 := fun j => Classical.choose (h3 j)
  let x4 : Fin 23 → Fin 2 := fun j => Classical.choose (h4 j)
  let x5 : Fin 23 → Fin 4 := fun j => Classical.choose (h5 j)
  let x6 : Fin 23 → Fin 4 := fun j => Classical.choose (h6 j)
  let x7 : Fin 23 → Fin 6 := fun j => Classical.choose (h7 j)
  let x8 : Fin 23 → Fin 8 := fun j => Classical.choose (h8 j)
  have hx0 (j : Fin 23) : labelSum editedLabel40 (fun i => A i j) 0 = 2*((x0 j).val : ℤ)-1 := Classical.choose_spec (h0 j)
  have hx1 (j : Fin 23) : labelSum editedLabel40 (fun i => A i j) 1 = 2*((x1 j).val : ℤ)-1 := Classical.choose_spec (h1 j)
  have hx2 (j : Fin 23) : labelSum editedLabel40 (fun i => A i j) 2 = 2*((x2 j).val : ℤ)-1 := Classical.choose_spec (h2 j)
  have hx3 (j : Fin 23) : labelSum editedLabel40 (fun i => A i j) 3 = 2*((x3 j).val : ℤ)-1 := Classical.choose_spec (h3 j)
  have hx4 (j : Fin 23) : labelSum editedLabel40 (fun i => A i j) 4 = 2*((x4 j).val : ℤ)-1 := Classical.choose_spec (h4 j)
  have hx5 (j : Fin 23) : labelSum editedLabel40 (fun i => A i j) 5 = 2*((x5 j).val : ℤ)-3 := Classical.choose_spec (h5 j)
  have hx6 (j : Fin 23) : labelSum editedLabel40 (fun i => A i j) 6 = 2*((x6 j).val : ℤ)-3 := Classical.choose_spec (h6 j)
  have hx7 (j : Fin 23) : labelSum editedLabel40 (fun i => A i j) 7 = 2*((x7 j).val : ℤ)-5 := Classical.choose_spec (h7 j)
  have hx8 (j : Fin 23) : labelSum editedLabel40 (fun i => A i j) 8 = 2*((x8 j).val : ℤ)-7 := Classical.choose_spec (h8 j)
  have hp (j : Fin 23) : editedProfile40 (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (x7 j) (x8 j) := by
    have he := grouped_profile_equation A editedLabel40 editedCoeff40 64800 hA hd (by rw [hG]; exact editedInverse40) j
    rw [editedQuad40_expansion] at he
    unfold editedPoly40 at he
    rw [hx0 j, hx1 j, hx2 j, hx3 j, hx4 j, hx5 j, hx6 j, hx7 j, hx8 j] at he
    exact he
  have hm0 := label_sum_moment A editedLabel40 0 0
  rw [hG] at hm0
  have hv0 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel40 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel40 k = 0), editedGram40 i k) = (23 : ℤ) := by decide +kernel
  rw [hv0] at hm0
  have hm1 := label_sum_moment A editedLabel40 0 7
  rw [hG] at hm1
  have hv1 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel40 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel40 k = 7), editedGram40 i k) = (-5 : ℤ) := by decide +kernel
  rw [hv1] at hm1
  let f : Fin 23 → Fin 2 → ℤ := fun j => ![labelSum editedLabel40 (fun i => A i j) 0 * labelSum editedLabel40 (fun i => A i j) 0, labelSum editedLabel40 (fun i => A i j) 0 * labelSum editedLabel40 (fun i => A i j) 7]
  have hm : ∀ i : Fin 2, (∑ j, f j i) = (![23, -5] : Fin 2 → ℤ) i := by
    intro i
    fin_cases i
    · exact hm0
    · exact hm1
  apply modular_moment_obstruction (![2, 1] : Fin 2 → ℤ) (![23, -5] : Fin 2 → ℤ) f hm
  · intro j
    have h := editedProfile40_modular (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (x7 j) (x8 j) (hp j)
    have hs : (∑ i : Fin 2, (![2, 1] : Fin 2 → ℤ) i * f j i) =
        (2) * (labelSum editedLabel40 (fun i => A i j) 0 * labelSum editedLabel40 (fun i => A i j) 0) + (1) * (labelSum editedLabel40 (fun i => A i j) 0 * labelSum editedLabel40 (fun i => A i j) 7) := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
      change ((2) * (labelSum editedLabel40 (fun i => A i j) 0 * labelSum editedLabel40 (fun i => A i j) 0) + ((1) * (labelSum editedLabel40 (fun i => A i j) 0 * labelSum editedLabel40 (fun i => A i j) 7) + 0)) = _
      ring
    rw [hs, hx0 j, hx7 j]
    exact h
  · norm_num [Fin.sum_univ_succ]

end Hadamard
