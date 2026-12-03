module

public import Hadamard.Bounds.GroupedInverse
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- R16 representative 10: [1, 1, 2, 2, 2, 4, 11], edited block pair [6, 6].
def editedLabel10 : Fin 23 → Fin 9 := ![2, 3, 4, 4, 5, 5, 6, 6, 7, 7, 7, 7, 0, 1, 8, 8, 8, 8, 8, 8, 8, 8, 8]
def editedCoeff10 : ZMatrix 9 := !![3479, -12705, -3675, -3675, -3150, -3150, -3150, -2450, 6020; -12705, 3479, -3675, -3675, -3150, -3150, -3150, -2450, 6020; -3675, -3675, 8099, -8085, -6930, -6930, -6930, -5390, -2940; -3675, -3675, -8085, 8099, -6930, -6930, -6930, -5390, -2940; -3150, -3150, -6930, -6930, 7932, -5940, -5940, -4620, -2520; -3150, -3150, -6930, -6930, -5940, 7932, -5940, -4620, -2520; -3150, -3150, -6930, -6930, -5940, -5940, 7932, -4620, -2520; -2450, -2450, -5390, -5390, -4620, -4620, -4620, 7196, -1960; 6020, 6020, -2940, -2940, -2520, -2520, -2520, -1960, 4816]
def editedBlock10 : ZMatrix 9 := !![3, -1, -1, -1, -1, -1, -1, -1, 3; -1, 3, -1, -1, -1, -1, -1, -1, 3; -1, -1, 3, -1, -1, -1, -1, -1, -1; -1, -1, -1, 3, -1, -1, -1, -1, -1; -1, -1, -1, -1, 3, -1, -1, -1, -1; -1, -1, -1, -1, -1, 3, -1, -1, -1; -1, -1, -1, -1, -1, -1, 3, -1, -1; -1, -1, -1, -1, -1, -1, -1, 3, -1; 3, 3, -1, -1, -1, -1, -1, -1, 3]
def editedGram10 : ZMatrix 23 := Matrix.of fun i j =>
  if i = j then 23 else editedBlock10 (editedLabel10 i) (editedLabel10 j)

def editedPoly10 (s : Fin 9 → ℤ) : ℤ := (3479) * s 0 * s 0 + (-25410) * s 0 * s 1 + (-7350) * s 0 * s 2 + (-7350) * s 0 * s 3 + (-6300) * s 0 * s 4 + (-6300) * s 0 * s 5 + (-6300) * s 0 * s 6 + (-4900) * s 0 * s 7 + (12040) * s 0 * s 8 + (3479) * s 1 * s 1 + (-7350) * s 1 * s 2 + (-7350) * s 1 * s 3 + (-6300) * s 1 * s 4 + (-6300) * s 1 * s 5 + (-6300) * s 1 * s 6 + (-4900) * s 1 * s 7 + (12040) * s 1 * s 8 + (8099) * s 2 * s 2 + (-16170) * s 2 * s 3 + (-13860) * s 2 * s 4 + (-13860) * s 2 * s 5 + (-13860) * s 2 * s 6 + (-10780) * s 2 * s 7 + (-5880) * s 2 * s 8 + (8099) * s 3 * s 3 + (-13860) * s 3 * s 4 + (-13860) * s 3 * s 5 + (-13860) * s 3 * s 6 + (-10780) * s 3 * s 7 + (-5880) * s 3 * s 8 + (7932) * s 4 * s 4 + (-11880) * s 4 * s 5 + (-11880) * s 4 * s 6 + (-9240) * s 4 * s 7 + (-5040) * s 4 * s 8 + (7932) * s 5 * s 5 + (-11880) * s 5 * s 6 + (-9240) * s 5 * s 7 + (-5040) * s 5 * s 8 + (7932) * s 6 * s 6 + (-9240) * s 6 * s 7 + (-5040) * s 6 * s 8 + (7196) * s 7 * s 7 + (-3920) * s 7 * s 8 + (4816) * s 8 * s 8

theorem editedQuad10_expansion (s : Fin 9 → ℤ) : groupedQuad editedCoeff10 s = editedPoly10 s := by
  simp only [groupedQuad, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (((3479) * s 0 * s 0 + ((-12705) * s 0 * s 1 + ((-3675) * s 0 * s 2 + ((-3675) * s 0 * s 3 + ((-3150) * s 0 * s 4 + ((-3150) * s 0 * s 5 + ((-3150) * s 0 * s 6 + ((-2450) * s 0 * s 7 + ((6020) * s 0 * s 8 + 0))))))))) + (((-12705) * s 1 * s 0 + ((3479) * s 1 * s 1 + ((-3675) * s 1 * s 2 + ((-3675) * s 1 * s 3 + ((-3150) * s 1 * s 4 + ((-3150) * s 1 * s 5 + ((-3150) * s 1 * s 6 + ((-2450) * s 1 * s 7 + ((6020) * s 1 * s 8 + 0))))))))) + (((-3675) * s 2 * s 0 + ((-3675) * s 2 * s 1 + ((8099) * s 2 * s 2 + ((-8085) * s 2 * s 3 + ((-6930) * s 2 * s 4 + ((-6930) * s 2 * s 5 + ((-6930) * s 2 * s 6 + ((-5390) * s 2 * s 7 + ((-2940) * s 2 * s 8 + 0))))))))) + (((-3675) * s 3 * s 0 + ((-3675) * s 3 * s 1 + ((-8085) * s 3 * s 2 + ((8099) * s 3 * s 3 + ((-6930) * s 3 * s 4 + ((-6930) * s 3 * s 5 + ((-6930) * s 3 * s 6 + ((-5390) * s 3 * s 7 + ((-2940) * s 3 * s 8 + 0))))))))) + (((-3150) * s 4 * s 0 + ((-3150) * s 4 * s 1 + ((-6930) * s 4 * s 2 + ((-6930) * s 4 * s 3 + ((7932) * s 4 * s 4 + ((-5940) * s 4 * s 5 + ((-5940) * s 4 * s 6 + ((-4620) * s 4 * s 7 + ((-2520) * s 4 * s 8 + 0))))))))) + (((-3150) * s 5 * s 0 + ((-3150) * s 5 * s 1 + ((-6930) * s 5 * s 2 + ((-6930) * s 5 * s 3 + ((-5940) * s 5 * s 4 + ((7932) * s 5 * s 5 + ((-5940) * s 5 * s 6 + ((-4620) * s 5 * s 7 + ((-2520) * s 5 * s 8 + 0))))))))) + (((-3150) * s 6 * s 0 + ((-3150) * s 6 * s 1 + ((-6930) * s 6 * s 2 + ((-6930) * s 6 * s 3 + ((-5940) * s 6 * s 4 + ((-5940) * s 6 * s 5 + ((7932) * s 6 * s 6 + ((-4620) * s 6 * s 7 + ((-2520) * s 6 * s 8 + 0))))))))) + (((-2450) * s 7 * s 0 + ((-2450) * s 7 * s 1 + ((-5390) * s 7 * s 2 + ((-5390) * s 7 * s 3 + ((-4620) * s 7 * s 4 + ((-4620) * s 7 * s 5 + ((-4620) * s 7 * s 6 + ((7196) * s 7 * s 7 + ((-1960) * s 7 * s 8 + 0))))))))) + (((6020) * s 8 * s 0 + ((6020) * s 8 * s 1 + ((-2940) * s 8 * s 2 + ((-2940) * s 8 * s 3 + ((-2520) * s 8 * s 4 + ((-2520) * s 8 * s 5 + ((-2520) * s 8 * s 6 + ((-1960) * s 8 * s 7 + ((4816) * s 8 * s 8 + 0))))))))) + 0))))))))) = editedPoly10 s
  unfold editedPoly10
  ring

def editedS10 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 2) (x4 : Fin 3) (x5 : Fin 3) (x6 : Fin 3) (x7 : Fin 5) (x8 : Fin 10) : Fin 9 → ℤ := ![2*(x0.val : ℤ)-1, 2*(x1.val : ℤ)-1, 2*(x2.val : ℤ)-1, 2*(x3.val : ℤ)-1, 2*(x4.val : ℤ)-2, 2*(x5.val : ℤ)-2, 2*(x6.val : ℤ)-2, 2*(x7.val : ℤ)-4, 2*(x8.val : ℤ)-9]
def editedProfile10 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 2) (x4 : Fin 3) (x5 : Fin 3) (x6 : Fin 3) (x7 : Fin 5) (x8 : Fin 10) : Prop := editedPoly10 (editedS10 x0 x1 x2 x3 x4 x5 x6 x7 x8) = 291312

set_option maxRecDepth 8192 in
set_option maxHeartbeats 60000000 in
theorem editedProfile10_modular (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) : ∀ (x3 : Fin 2) (x4 : Fin 3) (x5 : Fin 3) (x6 : Fin 3) (x7 : Fin 5) (x8 : Fin 10),
    editedProfile10 x0 x1 x2 x3 x4 x5 x6 x7 x8 → ((1) * ((editedS10 x0 x1 x2 x3 x4 x5 x6 x7 x8) 0 * (editedS10 x0 x1 x2 x3 x4 x5 x6 x7 x8) 0)) % 3 = 0 := by
  unfold editedProfile10
  fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem editedInverse10 : editedGram10 * groupedInverse editedLabel10 editedCoeff10 97104 =
    (1942080 : ℤ) • (1 : ZMatrix 23) := by
  have h : ∀ i j : Fin 23, (editedGram10 * groupedInverse editedLabel10 editedCoeff10 97104) i j =
      ((1942080 : ℤ) • (1 : ZMatrix 23)) i j := by
    intro i
    fin_cases i <;> decide +kernel
  ext i j
  exact h i j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem no_editedGram10 {A : ZMatrix 23} (hA : IsSign A) (hd : A.det ≠ 0)
    (hG : gram A = editedGram10) : False := by
  have h0 (j : Fin 23) := label_sum_domain (k := 1) editedLabel10 0 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h1 (j : Fin 23) := label_sum_domain (k := 1) editedLabel10 1 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h2 (j : Fin 23) := label_sum_domain (k := 1) editedLabel10 2 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h3 (j : Fin 23) := label_sum_domain (k := 1) editedLabel10 3 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h4 (j : Fin 23) := label_sum_domain (k := 2) editedLabel10 4 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h5 (j : Fin 23) := label_sum_domain (k := 2) editedLabel10 5 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h6 (j : Fin 23) := label_sum_domain (k := 2) editedLabel10 6 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h7 (j : Fin 23) := label_sum_domain (k := 4) editedLabel10 7 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h8 (j : Fin 23) := label_sum_domain (k := 9) editedLabel10 8 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  let x0 : Fin 23 → Fin 2 := fun j => Classical.choose (h0 j)
  let x1 : Fin 23 → Fin 2 := fun j => Classical.choose (h1 j)
  let x2 : Fin 23 → Fin 2 := fun j => Classical.choose (h2 j)
  let x3 : Fin 23 → Fin 2 := fun j => Classical.choose (h3 j)
  let x4 : Fin 23 → Fin 3 := fun j => Classical.choose (h4 j)
  let x5 : Fin 23 → Fin 3 := fun j => Classical.choose (h5 j)
  let x6 : Fin 23 → Fin 3 := fun j => Classical.choose (h6 j)
  let x7 : Fin 23 → Fin 5 := fun j => Classical.choose (h7 j)
  let x8 : Fin 23 → Fin 10 := fun j => Classical.choose (h8 j)
  have hx0 (j : Fin 23) : labelSum editedLabel10 (fun i => A i j) 0 = 2*((x0 j).val : ℤ)-1 := Classical.choose_spec (h0 j)
  have hx1 (j : Fin 23) : labelSum editedLabel10 (fun i => A i j) 1 = 2*((x1 j).val : ℤ)-1 := Classical.choose_spec (h1 j)
  have hx2 (j : Fin 23) : labelSum editedLabel10 (fun i => A i j) 2 = 2*((x2 j).val : ℤ)-1 := Classical.choose_spec (h2 j)
  have hx3 (j : Fin 23) : labelSum editedLabel10 (fun i => A i j) 3 = 2*((x3 j).val : ℤ)-1 := Classical.choose_spec (h3 j)
  have hx4 (j : Fin 23) : labelSum editedLabel10 (fun i => A i j) 4 = 2*((x4 j).val : ℤ)-2 := Classical.choose_spec (h4 j)
  have hx5 (j : Fin 23) : labelSum editedLabel10 (fun i => A i j) 5 = 2*((x5 j).val : ℤ)-2 := Classical.choose_spec (h5 j)
  have hx6 (j : Fin 23) : labelSum editedLabel10 (fun i => A i j) 6 = 2*((x6 j).val : ℤ)-2 := Classical.choose_spec (h6 j)
  have hx7 (j : Fin 23) : labelSum editedLabel10 (fun i => A i j) 7 = 2*((x7 j).val : ℤ)-4 := Classical.choose_spec (h7 j)
  have hx8 (j : Fin 23) : labelSum editedLabel10 (fun i => A i j) 8 = 2*((x8 j).val : ℤ)-9 := Classical.choose_spec (h8 j)
  have hp (j : Fin 23) : editedProfile10 (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (x7 j) (x8 j) := by
    have he := grouped_profile_equation A editedLabel10 editedCoeff10 97104 hA hd (by rw [hG]; exact editedInverse10) j
    rw [editedQuad10_expansion] at he
    unfold editedPoly10 at he
    rw [hx0 j, hx1 j, hx2 j, hx3 j, hx4 j, hx5 j, hx6 j, hx7 j, hx8 j] at he
    exact he
  have hm0 := label_sum_moment A editedLabel10 0 0
  rw [hG] at hm0
  have hv0 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel10 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel10 k = 0), editedGram10 i k) = (23 : ℤ) := by decide +kernel
  rw [hv0] at hm0
  let f : Fin 23 → Fin 1 → ℤ := fun j => ![labelSum editedLabel10 (fun i => A i j) 0 * labelSum editedLabel10 (fun i => A i j) 0]
  have hm : ∀ i : Fin 1, (∑ j, f j i) = (![23] : Fin 1 → ℤ) i := by
    intro i
    fin_cases i
    · exact hm0
  apply modular_moment_obstruction (![1] : Fin 1 → ℤ) (![23] : Fin 1 → ℤ) f hm
  · intro j
    have h := editedProfile10_modular (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (x7 j) (x8 j) (hp j)
    have hs : (∑ i : Fin 1, (![1] : Fin 1 → ℤ) i * f j i) =
        (1) * (labelSum editedLabel10 (fun i => A i j) 0 * labelSum editedLabel10 (fun i => A i j) 0) := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
      change ((1) * (labelSum editedLabel10 (fun i => A i j) 0 * labelSum editedLabel10 (fun i => A i j) 0) + 0) = _
      ring
    rw [hs, hx0 j]
    exact h
  · norm_num [Fin.sum_univ_succ]

end Hadamard
