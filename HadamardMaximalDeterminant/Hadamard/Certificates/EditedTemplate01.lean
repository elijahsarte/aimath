module

public import Hadamard.Bounds.GroupedInverse
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- One non-template Gram matrix: a single -1 to +3 edit in (1,1,1,5,5,10).
def editedLabel01 : Fin 23 → Fin 7 := ![0, 2, 3, 1, 4, 4, 4, 4, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6]
def editedCoeff01 : ZMatrix 7 := !![2490, 4050, -2250, -2250, -1950, -1350, -900; 4050, 1890, -1050, -1050, 2700, -630, -420; -2250, -1050, 2990, -2425, -1500, -1455, -970; -2250, -1050, -2425, 2990, -1500, -1455, -970; -1950, 2700, -1500, -1500, 2310, -900, -600; -1350, -630, -1455, -1455, -900, 2376, -582; -900, -420, -970, -970, -600, -582, 1778]
def editedBlock01 : ZMatrix 7 := !![3, 3, -1, -1, -1, -1, -1; 3, 3, -1, -1, 3, -1, -1; -1, -1, 3, -1, -1, -1, -1; -1, -1, -1, 3, -1, -1, -1; -1, 3, -1, -1, 3, -1, -1; -1, -1, -1, -1, -1, 3, -1; -1, -1, -1, -1, -1, -1, 3]
def editedGram01 : ZMatrix 23 := Matrix.of fun i j =>
  if i = j then 23 else editedBlock01 (editedLabel01 i) (editedLabel01 j)

def editedPoly01 (s : Fin 7 → ℤ) : ℤ :=
  (2490) * s 0 * s 0 + (8100) * s 0 * s 1 + (-4500) * s 0 * s 2 + (-4500) * s 0 * s 3 + (-3900) * s 0 * s 4 + (-2700) * s 0 * s 5 + (-1800) * s 0 * s 6 + (1890) * s 1 * s 1 + (-2100) * s 1 * s 2 + (-2100) * s 1 * s 3 + (5400) * s 1 * s 4 + (-1260) * s 1 * s 5 + (-840) * s 1 * s 6 + (2990) * s 2 * s 2 + (-4850) * s 2 * s 3 + (-3000) * s 2 * s 4 + (-2910) * s 2 * s 5 + (-1940) * s 2 * s 6 + (2990) * s 3 * s 3 + (-3000) * s 3 * s 4 + (-2910) * s 3 * s 5 + (-1940) * s 3 * s 6 + (2310) * s 4 * s 4 + (-1800) * s 4 * s 5 + (-1200) * s 4 * s 6 + (2376) * s 5 * s 5 + (-1164) * s 5 * s 6 + (1778) * s 6 * s 6

theorem editedQuad01_expansion (s : Fin 7 → ℤ) : groupedQuad editedCoeff01 s = editedPoly01 s := by
  simp only [groupedQuad, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (((2490) * s 0 * s 0 + ((4050) * s 0 * s 1 + ((-2250) * s 0 * s 2 + ((-2250) * s 0 * s 3 + ((-1950) * s 0 * s 4 + ((-1350) * s 0 * s 5 + ((-900) * s 0 * s 6 + 0))))))) + (((4050) * s 1 * s 0 + ((1890) * s 1 * s 1 + ((-1050) * s 1 * s 2 + ((-1050) * s 1 * s 3 + ((2700) * s 1 * s 4 + ((-630) * s 1 * s 5 + ((-420) * s 1 * s 6 + 0))))))) + (((-2250) * s 2 * s 0 + ((-1050) * s 2 * s 1 + ((2990) * s 2 * s 2 + ((-2425) * s 2 * s 3 + ((-1500) * s 2 * s 4 + ((-1455) * s 2 * s 5 + ((-970) * s 2 * s 6 + 0))))))) + (((-2250) * s 3 * s 0 + ((-1050) * s 3 * s 1 + ((-2425) * s 3 * s 2 + ((2990) * s 3 * s 3 + ((-1500) * s 3 * s 4 + ((-1455) * s 3 * s 5 + ((-970) * s 3 * s 6 + 0))))))) + (((-1950) * s 4 * s 0 + ((2700) * s 4 * s 1 + ((-1500) * s 4 * s 2 + ((-1500) * s 4 * s 3 + ((2310) * s 4 * s 4 + ((-900) * s 4 * s 5 + ((-600) * s 4 * s 6 + 0))))))) + (((-1350) * s 5 * s 0 + ((-630) * s 5 * s 1 + ((-1455) * s 5 * s 2 + ((-1455) * s 5 * s 3 + ((-900) * s 5 * s 4 + ((2376) * s 5 * s 5 + ((-582) * s 5 * s 6 + 0))))))) + (((-900) * s 6 * s 0 + ((-420) * s 6 * s 1 + ((-970) * s 6 * s 2 + ((-970) * s 6 * s 3 + ((-600) * s 6 * s 4 + ((-582) * s 6 * s 5 + ((1778) * s 6 * s 6 + 0))))))) + 0))))))) = editedPoly01 s
  unfold editedPoly01
  ring

def editedS01 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 2) (x4 : Fin 5) (x5 : Fin 6) (x6 : Fin 11) : Fin 7 → ℤ := ![2*(x0.val : ℤ)-1, 2*(x1.val : ℤ)-1, 2*(x2.val : ℤ)-1, 2*(x3.val : ℤ)-1, 2*(x4.val : ℤ)-4, 2*(x5.val : ℤ)-5, 2*(x6.val : ℤ)-10]

def editedProfile01 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 2) (x4 : Fin 5) (x5 : Fin 6) (x6 : Fin 11) : Prop := editedPoly01 (editedS01 x0 x1 x2 x3 x4 x5 x6) = 97470

-- Full finite domain (including both global column signs).
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem editedProfile01_modular (x0 x1 x2 : Fin 2) : ∀ (x3 : Fin 2) (x4 : Fin 5) (x5 : Fin 6) (x6 : Fin 11),
    editedProfile01 x0 x1 x2 x3 x4 x5 x6 →
      (((editedS01 x0 x1 x2 x3 x4 x5 x6) 0 + (editedS01 x0 x1 x2 x3 x4 x5 x6) 1) * ((editedS01 x0 x1 x2 x3 x4 x5 x6) 2 + (editedS01 x0 x1 x2 x3 x4 x5 x6) 3)) % 3 = 0 := by
  unfold editedProfile01
  fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem editedInverse01 : editedGram01 * groupedInverse editedLabel01 editedCoeff01 32490 =
    (649800 : ℤ) • (1 : ZMatrix 23) := by
  have h : ∀ i j : Fin 23, (editedGram01 * groupedInverse editedLabel01 editedCoeff01 32490) i j =
      ((649800 : ℤ) • (1 : ZMatrix 23)) i j := by
    intro i
    fin_cases i <;> decide +kernel
  ext i j
  exact h i j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem no_editedGram01 {A : ZMatrix 23} (hA : IsSign A) (hd : A.det ≠ 0)
    (hG : gram A = editedGram01) : False := by
  have h0 (j : Fin 23) := label_sum_domain (k := 1) editedLabel01 0 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h1 (j : Fin 23) := label_sum_domain (k := 1) editedLabel01 1 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h2 (j : Fin 23) := label_sum_domain (k := 1) editedLabel01 2 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h3 (j : Fin 23) := label_sum_domain (k := 1) editedLabel01 3 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h4 (j : Fin 23) := label_sum_domain (k := 4) editedLabel01 4 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h5 (j : Fin 23) := label_sum_domain (k := 5) editedLabel01 5 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h6 (j : Fin 23) := label_sum_domain (k := 10) editedLabel01 6 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  let x0 : Fin 23 → Fin 2 := fun j => Classical.choose (h0 j)
  let x1 : Fin 23 → Fin 2 := fun j => Classical.choose (h1 j)
  let x2 : Fin 23 → Fin 2 := fun j => Classical.choose (h2 j)
  let x3 : Fin 23 → Fin 2 := fun j => Classical.choose (h3 j)
  let x4 : Fin 23 → Fin 5 := fun j => Classical.choose (h4 j)
  let x5 : Fin 23 → Fin 6 := fun j => Classical.choose (h5 j)
  let x6 : Fin 23 → Fin 11 := fun j => Classical.choose (h6 j)
  have hx0 (j : Fin 23) : labelSum editedLabel01 (fun i => A i j) 0 = 2*((x0 j).val : ℤ)-1 := Classical.choose_spec (h0 j)
  have hx1 (j : Fin 23) : labelSum editedLabel01 (fun i => A i j) 1 = 2*((x1 j).val : ℤ)-1 := Classical.choose_spec (h1 j)
  have hx2 (j : Fin 23) : labelSum editedLabel01 (fun i => A i j) 2 = 2*((x2 j).val : ℤ)-1 := Classical.choose_spec (h2 j)
  have hx3 (j : Fin 23) : labelSum editedLabel01 (fun i => A i j) 3 = 2*((x3 j).val : ℤ)-1 := Classical.choose_spec (h3 j)
  have hx4 (j : Fin 23) : labelSum editedLabel01 (fun i => A i j) 4 = 2*((x4 j).val : ℤ)-4 := Classical.choose_spec (h4 j)
  have hx5 (j : Fin 23) : labelSum editedLabel01 (fun i => A i j) 5 = 2*((x5 j).val : ℤ)-5 := Classical.choose_spec (h5 j)
  have hx6 (j : Fin 23) : labelSum editedLabel01 (fun i => A i j) 6 = 2*((x6 j).val : ℤ)-10 := Classical.choose_spec (h6 j)
  have hp (j : Fin 23) : editedProfile01 (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) := by
    have he := grouped_profile_equation A editedLabel01 editedCoeff01 32490 hA hd (by rw [hG]; exact editedInverse01) j
    rw [editedQuad01_expansion] at he
    unfold editedPoly01 at he
    rw [hx0 j, hx1 j, hx2 j, hx3 j, hx4 j, hx5 j, hx6 j] at he
    exact he
  have hm0 := label_sum_moment A editedLabel01 0 2
  rw [hG] at hm0
  have hv0 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel01 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel01 k = 2), editedGram01 i k) = (-1 : ℤ) := by decide +kernel
  rw [hv0] at hm0
  have hm1 := label_sum_moment A editedLabel01 0 3
  rw [hG] at hm1
  have hv1 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel01 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel01 k = 3), editedGram01 i k) = (-1 : ℤ) := by decide +kernel
  rw [hv1] at hm1
  have hm2 := label_sum_moment A editedLabel01 1 2
  rw [hG] at hm2
  have hv2 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel01 i = 1),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel01 k = 2), editedGram01 i k) = (-1 : ℤ) := by decide +kernel
  rw [hv2] at hm2
  have hm3 := label_sum_moment A editedLabel01 1 3
  rw [hG] at hm3
  have hv3 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel01 i = 1),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel01 k = 3), editedGram01 i k) = (-1 : ℤ) := by decide +kernel
  rw [hv3] at hm3
  let f : Fin 23 → Fin 4 → ℤ := fun j => ![labelSum editedLabel01 (fun i => A i j) 0 * labelSum editedLabel01 (fun i => A i j) 2, labelSum editedLabel01 (fun i => A i j) 0 * labelSum editedLabel01 (fun i => A i j) 3, labelSum editedLabel01 (fun i => A i j) 1 * labelSum editedLabel01 (fun i => A i j) 2, labelSum editedLabel01 (fun i => A i j) 1 * labelSum editedLabel01 (fun i => A i j) 3]
  have hm : ∀ i : Fin 4, (∑ j, f j i) = (![-1,-1,-1,-1] : Fin 4 → ℤ) i := by
    intro i
    fin_cases i
    · exact hm0
    · exact hm1
    · exact hm2
    · exact hm3
  apply modular_moment_obstruction (![1,1,1,1] : Fin 4 → ℤ) (![-1,-1,-1,-1] : Fin 4 → ℤ) f hm
  · intro j
    have h := editedProfile01_modular (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (hp j)
    have hs : (∑ i : Fin 4, (![1,1,1,1] : Fin 4 → ℤ) i * f j i) =
        (labelSum editedLabel01 (fun i => A i j) 0 + labelSum editedLabel01 (fun i => A i j) 1) *
        (labelSum editedLabel01 (fun i => A i j) 2 + labelSum editedLabel01 (fun i => A i j) 3) := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
      change 1 * (labelSum editedLabel01 (fun i => A i j) 0 * labelSum editedLabel01 (fun i => A i j) 2) +
        (1 * (labelSum editedLabel01 (fun i => A i j) 0 * labelSum editedLabel01 (fun i => A i j) 3) +
        (1 * (labelSum editedLabel01 (fun i => A i j) 1 * labelSum editedLabel01 (fun i => A i j) 2) +
        (1 * (labelSum editedLabel01 (fun i => A i j) 1 * labelSum editedLabel01 (fun i => A i j) 3) + 0))) = _
      ring
    rw [hs, hx0 j, hx1 j, hx2 j, hx3 j]
    exact h
  · norm_num [Fin.sum_univ_succ]

end Hadamard
