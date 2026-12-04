module

public import Hadamard.Bounds.GroupedInverse
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- R16 representative 18: [1, 1, 2, 2, 4, 5, 8], edited block pair [0, 6].
def editedLabel18 : Fin 23 → Fin 8 := ![0, 2, 3, 3, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 1, 7, 7, 7, 7, 7, 7, 7]
def editedCoeff18 : ZMatrix 8 := !![21940, 49800, -31500, -27000, -27000, -21000, -18900, -19900; 49800, 14940, -9450, -8100, -8100, -6300, -5670, 24900; -31500, -9450, 28665, -28350, -28350, -22050, -19845, -15750; -27000, -8100, -28350, 28620, -24300, -18900, -17010, -13500; -27000, -8100, -28350, -24300, 28620, -18900, -17010, -13500; -21000, -6300, -22050, -18900, -18900, 26460, -13230, -10500; -18900, -5670, -19845, -17010, -17010, -13230, 25137, -9450; -19900, 24900, -15750, -13500, -13500, -10500, -9450, 20920]
def editedBlock18 : ZMatrix 8 := !![3, 3, -1, -1, -1, -1, -1, -1; 3, 3, -1, -1, -1, -1, -1, 3; -1, -1, 3, -1, -1, -1, -1, -1; -1, -1, -1, 3, -1, -1, -1, -1; -1, -1, -1, -1, 3, -1, -1, -1; -1, -1, -1, -1, -1, 3, -1, -1; -1, -1, -1, -1, -1, -1, 3, -1; -1, 3, -1, -1, -1, -1, -1, 3]
def editedGram18 : ZMatrix 23 := Matrix.of fun i j =>
  if i = j then 23 else editedBlock18 (editedLabel18 i) (editedLabel18 j)

def editedPoly18 (s : Fin 8 → ℤ) : ℤ := (21940) * s 0 * s 0 + (99600) * s 0 * s 1 + (-63000) * s 0 * s 2 + (-54000) * s 0 * s 3 + (-54000) * s 0 * s 4 + (-42000) * s 0 * s 5 + (-37800) * s 0 * s 6 + (-39800) * s 0 * s 7 + (14940) * s 1 * s 1 + (-18900) * s 1 * s 2 + (-16200) * s 1 * s 3 + (-16200) * s 1 * s 4 + (-12600) * s 1 * s 5 + (-11340) * s 1 * s 6 + (49800) * s 1 * s 7 + (28665) * s 2 * s 2 + (-56700) * s 2 * s 3 + (-56700) * s 2 * s 4 + (-44100) * s 2 * s 5 + (-39690) * s 2 * s 6 + (-31500) * s 2 * s 7 + (28620) * s 3 * s 3 + (-48600) * s 3 * s 4 + (-37800) * s 3 * s 5 + (-34020) * s 3 * s 6 + (-27000) * s 3 * s 7 + (28620) * s 4 * s 4 + (-37800) * s 4 * s 5 + (-34020) * s 4 * s 6 + (-27000) * s 4 * s 7 + (26460) * s 5 * s 5 + (-26460) * s 5 * s 6 + (-21000) * s 5 * s 7 + (25137) * s 6 * s 6 + (-18900) * s 6 * s 7 + (20920) * s 7 * s 7

theorem editedQuad18_expansion (s : Fin 8 → ℤ) : groupedQuad editedCoeff18 s = editedPoly18 s := by
  simp only [groupedQuad, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (((21940) * s 0 * s 0 + ((49800) * s 0 * s 1 + ((-31500) * s 0 * s 2 + ((-27000) * s 0 * s 3 + ((-27000) * s 0 * s 4 + ((-21000) * s 0 * s 5 + ((-18900) * s 0 * s 6 + ((-19900) * s 0 * s 7 + 0)))))))) + (((49800) * s 1 * s 0 + ((14940) * s 1 * s 1 + ((-9450) * s 1 * s 2 + ((-8100) * s 1 * s 3 + ((-8100) * s 1 * s 4 + ((-6300) * s 1 * s 5 + ((-5670) * s 1 * s 6 + ((24900) * s 1 * s 7 + 0)))))))) + (((-31500) * s 2 * s 0 + ((-9450) * s 2 * s 1 + ((28665) * s 2 * s 2 + ((-28350) * s 2 * s 3 + ((-28350) * s 2 * s 4 + ((-22050) * s 2 * s 5 + ((-19845) * s 2 * s 6 + ((-15750) * s 2 * s 7 + 0)))))))) + (((-27000) * s 3 * s 0 + ((-8100) * s 3 * s 1 + ((-28350) * s 3 * s 2 + ((28620) * s 3 * s 3 + ((-24300) * s 3 * s 4 + ((-18900) * s 3 * s 5 + ((-17010) * s 3 * s 6 + ((-13500) * s 3 * s 7 + 0)))))))) + (((-27000) * s 4 * s 0 + ((-8100) * s 4 * s 1 + ((-28350) * s 4 * s 2 + ((-24300) * s 4 * s 3 + ((28620) * s 4 * s 4 + ((-18900) * s 4 * s 5 + ((-17010) * s 4 * s 6 + ((-13500) * s 4 * s 7 + 0)))))))) + (((-21000) * s 5 * s 0 + ((-6300) * s 5 * s 1 + ((-22050) * s 5 * s 2 + ((-18900) * s 5 * s 3 + ((-18900) * s 5 * s 4 + ((26460) * s 5 * s 5 + ((-13230) * s 5 * s 6 + ((-10500) * s 5 * s 7 + 0)))))))) + (((-18900) * s 6 * s 0 + ((-5670) * s 6 * s 1 + ((-19845) * s 6 * s 2 + ((-17010) * s 6 * s 3 + ((-17010) * s 6 * s 4 + ((-13230) * s 6 * s 5 + ((25137) * s 6 * s 6 + ((-9450) * s 6 * s 7 + 0)))))))) + (((-19900) * s 7 * s 0 + ((24900) * s 7 * s 1 + ((-15750) * s 7 * s 2 + ((-13500) * s 7 * s 3 + ((-13500) * s 7 * s 4 + ((-10500) * s 7 * s 5 + ((-9450) * s 7 * s 6 + ((20920) * s 7 * s 7 + 0)))))))) + 0)))))))) = editedPoly18 s
  unfold editedPoly18
  ring

def editedS18 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 3) (x4 : Fin 3) (x5 : Fin 5) (x6 : Fin 6) (x7 : Fin 8) : Fin 8 → ℤ := ![2*(x0.val : ℤ)-1, 2*(x1.val : ℤ)-1, 2*(x2.val : ℤ)-1, 2*(x3.val : ℤ)-2, 2*(x4.val : ℤ)-2, 2*(x5.val : ℤ)-4, 2*(x6.val : ℤ)-5, 2*(x7.val : ℤ)-7]
def editedProfile18 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 3) (x4 : Fin 3) (x5 : Fin 5) (x6 : Fin 6) (x7 : Fin 8) : Prop := editedPoly18 (editedS18 x0 x1 x2 x3 x4 x5 x6 x7) = 1111320

set_option maxRecDepth 8192 in
set_option maxHeartbeats 60000000 in
theorem editedProfile18_modular (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) : ∀ (x3 : Fin 3) (x4 : Fin 3) (x5 : Fin 5) (x6 : Fin 6) (x7 : Fin 8),
    editedProfile18 x0 x1 x2 x3 x4 x5 x6 x7 → ((2) * ((editedS18 x0 x1 x2 x3 x4 x5 x6 x7) 0 * (editedS18 x0 x1 x2 x3 x4 x5 x6 x7) 0) + (1) * ((editedS18 x0 x1 x2 x3 x4 x5 x6 x7) 0 * (editedS18 x0 x1 x2 x3 x4 x5 x6 x7) 1)) % 3 = 0 := by
  unfold editedProfile18
  fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem editedInverse18 : editedGram18 * groupedInverse editedLabel18 editedCoeff18 370440 =
    (7408800 : ℤ) • (1 : ZMatrix 23) := by
  have h : ∀ i j : Fin 23, (editedGram18 * groupedInverse editedLabel18 editedCoeff18 370440) i j =
      ((7408800 : ℤ) • (1 : ZMatrix 23)) i j := by
    intro i
    fin_cases i <;> decide +kernel
  ext i j
  exact h i j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem no_editedGram18 {A : ZMatrix 23} (hA : IsSign A) (hd : A.det ≠ 0)
    (hG : gram A = editedGram18) : False := by
  have h0 (j : Fin 23) := label_sum_domain (k := 1) editedLabel18 0 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h1 (j : Fin 23) := label_sum_domain (k := 1) editedLabel18 1 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h2 (j : Fin 23) := label_sum_domain (k := 1) editedLabel18 2 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h3 (j : Fin 23) := label_sum_domain (k := 2) editedLabel18 3 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h4 (j : Fin 23) := label_sum_domain (k := 2) editedLabel18 4 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h5 (j : Fin 23) := label_sum_domain (k := 4) editedLabel18 5 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h6 (j : Fin 23) := label_sum_domain (k := 5) editedLabel18 6 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h7 (j : Fin 23) := label_sum_domain (k := 7) editedLabel18 7 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  let x0 : Fin 23 → Fin 2 := fun j => Classical.choose (h0 j)
  let x1 : Fin 23 → Fin 2 := fun j => Classical.choose (h1 j)
  let x2 : Fin 23 → Fin 2 := fun j => Classical.choose (h2 j)
  let x3 : Fin 23 → Fin 3 := fun j => Classical.choose (h3 j)
  let x4 : Fin 23 → Fin 3 := fun j => Classical.choose (h4 j)
  let x5 : Fin 23 → Fin 5 := fun j => Classical.choose (h5 j)
  let x6 : Fin 23 → Fin 6 := fun j => Classical.choose (h6 j)
  let x7 : Fin 23 → Fin 8 := fun j => Classical.choose (h7 j)
  have hx0 (j : Fin 23) : labelSum editedLabel18 (fun i => A i j) 0 = 2*((x0 j).val : ℤ)-1 := Classical.choose_spec (h0 j)
  have hx1 (j : Fin 23) : labelSum editedLabel18 (fun i => A i j) 1 = 2*((x1 j).val : ℤ)-1 := Classical.choose_spec (h1 j)
  have hx2 (j : Fin 23) : labelSum editedLabel18 (fun i => A i j) 2 = 2*((x2 j).val : ℤ)-1 := Classical.choose_spec (h2 j)
  have hx3 (j : Fin 23) : labelSum editedLabel18 (fun i => A i j) 3 = 2*((x3 j).val : ℤ)-2 := Classical.choose_spec (h3 j)
  have hx4 (j : Fin 23) : labelSum editedLabel18 (fun i => A i j) 4 = 2*((x4 j).val : ℤ)-2 := Classical.choose_spec (h4 j)
  have hx5 (j : Fin 23) : labelSum editedLabel18 (fun i => A i j) 5 = 2*((x5 j).val : ℤ)-4 := Classical.choose_spec (h5 j)
  have hx6 (j : Fin 23) : labelSum editedLabel18 (fun i => A i j) 6 = 2*((x6 j).val : ℤ)-5 := Classical.choose_spec (h6 j)
  have hx7 (j : Fin 23) : labelSum editedLabel18 (fun i => A i j) 7 = 2*((x7 j).val : ℤ)-7 := Classical.choose_spec (h7 j)
  have hp (j : Fin 23) : editedProfile18 (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (x7 j) := by
    have he := grouped_profile_equation A editedLabel18 editedCoeff18 370440 hA hd (by rw [hG]; exact editedInverse18) j
    rw [editedQuad18_expansion] at he
    unfold editedPoly18 at he
    rw [hx0 j, hx1 j, hx2 j, hx3 j, hx4 j, hx5 j, hx6 j, hx7 j] at he
    exact he
  have hm0 := label_sum_moment A editedLabel18 0 0
  rw [hG] at hm0
  have hv0 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel18 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel18 k = 0), editedGram18 i k) = (23 : ℤ) := by decide +kernel
  rw [hv0] at hm0
  have hm1 := label_sum_moment A editedLabel18 0 1
  rw [hG] at hm1
  have hv1 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel18 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel18 k = 1), editedGram18 i k) = (3 : ℤ) := by decide +kernel
  rw [hv1] at hm1
  let f : Fin 23 → Fin 2 → ℤ := fun j => ![labelSum editedLabel18 (fun i => A i j) 0 * labelSum editedLabel18 (fun i => A i j) 0, labelSum editedLabel18 (fun i => A i j) 0 * labelSum editedLabel18 (fun i => A i j) 1]
  have hm : ∀ i : Fin 2, (∑ j, f j i) = (![23, 3] : Fin 2 → ℤ) i := by
    intro i
    fin_cases i
    · exact hm0
    · exact hm1
  apply modular_moment_obstruction (![2, 1] : Fin 2 → ℤ) (![23, 3] : Fin 2 → ℤ) f hm
  · intro j
    have h := editedProfile18_modular (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (x7 j) (hp j)
    have hs : (∑ i : Fin 2, (![2, 1] : Fin 2 → ℤ) i * f j i) =
        (2) * (labelSum editedLabel18 (fun i => A i j) 0 * labelSum editedLabel18 (fun i => A i j) 0) + (1) * (labelSum editedLabel18 (fun i => A i j) 0 * labelSum editedLabel18 (fun i => A i j) 1) := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
      change ((2) * (labelSum editedLabel18 (fun i => A i j) 0 * labelSum editedLabel18 (fun i => A i j) 0) + ((1) * (labelSum editedLabel18 (fun i => A i j) 0 * labelSum editedLabel18 (fun i => A i j) 1) + 0)) = _
      ring
    rw [hs, hx0 j, hx1 j]
    exact h
  · norm_num [Fin.sum_univ_succ]

end Hadamard
