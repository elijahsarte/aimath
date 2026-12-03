module

public import Hadamard.Bounds.GroupedInverse
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- R16 representative 5: [3, 4, 4, 6, 6], edited block pair [3, 4].
def editedLabel05 : Fin 23 → Fin 7 := ![2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 0, 5, 5, 5, 5, 5, 1, 6, 6, 6, 6, 6]
def editedCoeff05 : ZMatrix 7 := !![115, -1100, -225, -200, -200, 335, -70; -1100, 115, -225, -200, -200, -70, 335; -225, -225, 405, -225, -225, -180, -180; -200, -200, -225, 385, -200, -160, -160; -200, -200, -225, -200, 385, -160, -160; 335, -70, -180, -160, -160, 349, -137; -70, 335, -180, -160, -160, -137, 349]
def editedBlock05 : ZMatrix 7 := !![3, -5, -1, -1, -1, 3, -1; -5, 3, -1, -1, -1, -1, 3; -1, -1, 3, -1, -1, -1, -1; -1, -1, -1, 3, -1, -1, -1; -1, -1, -1, -1, 3, -1, -1; 3, -1, -1, -1, -1, 3, -1; -1, 3, -1, -1, -1, -1, 3]
def editedGram05 : ZMatrix 23 := Matrix.of fun i j =>
  if i = j then 23 else editedBlock05 (editedLabel05 i) (editedLabel05 j)

def editedPoly05 (s : Fin 7 → ℤ) : ℤ := (115) * s 0 * s 0 + (-2200) * s 0 * s 1 + (-450) * s 0 * s 2 + (-400) * s 0 * s 3 + (-400) * s 0 * s 4 + (670) * s 0 * s 5 + (-140) * s 0 * s 6 + (115) * s 1 * s 1 + (-450) * s 1 * s 2 + (-400) * s 1 * s 3 + (-400) * s 1 * s 4 + (-140) * s 1 * s 5 + (670) * s 1 * s 6 + (405) * s 2 * s 2 + (-450) * s 2 * s 3 + (-450) * s 2 * s 4 + (-360) * s 2 * s 5 + (-360) * s 2 * s 6 + (385) * s 3 * s 3 + (-400) * s 3 * s 4 + (-320) * s 3 * s 5 + (-320) * s 3 * s 6 + (385) * s 4 * s 4 + (-320) * s 4 * s 5 + (-320) * s 4 * s 6 + (349) * s 5 * s 5 + (-274) * s 5 * s 6 + (349) * s 6 * s 6

theorem editedQuad05_expansion (s : Fin 7 → ℤ) : groupedQuad editedCoeff05 s = editedPoly05 s := by
  simp only [groupedQuad, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (((115) * s 0 * s 0 + ((-1100) * s 0 * s 1 + ((-225) * s 0 * s 2 + ((-200) * s 0 * s 3 + ((-200) * s 0 * s 4 + ((335) * s 0 * s 5 + ((-70) * s 0 * s 6 + 0))))))) + (((-1100) * s 1 * s 0 + ((115) * s 1 * s 1 + ((-225) * s 1 * s 2 + ((-200) * s 1 * s 3 + ((-200) * s 1 * s 4 + ((-70) * s 1 * s 5 + ((335) * s 1 * s 6 + 0))))))) + (((-225) * s 2 * s 0 + ((-225) * s 2 * s 1 + ((405) * s 2 * s 2 + ((-225) * s 2 * s 3 + ((-225) * s 2 * s 4 + ((-180) * s 2 * s 5 + ((-180) * s 2 * s 6 + 0))))))) + (((-200) * s 3 * s 0 + ((-200) * s 3 * s 1 + ((-225) * s 3 * s 2 + ((385) * s 3 * s 3 + ((-200) * s 3 * s 4 + ((-160) * s 3 * s 5 + ((-160) * s 3 * s 6 + 0))))))) + (((-200) * s 4 * s 0 + ((-200) * s 4 * s 1 + ((-225) * s 4 * s 2 + ((-200) * s 4 * s 3 + ((385) * s 4 * s 4 + ((-160) * s 4 * s 5 + ((-160) * s 4 * s 6 + 0))))))) + (((335) * s 5 * s 0 + ((-70) * s 5 * s 1 + ((-180) * s 5 * s 2 + ((-160) * s 5 * s 3 + ((-160) * s 5 * s 4 + ((349) * s 5 * s 5 + ((-137) * s 5 * s 6 + 0))))))) + (((-70) * s 6 * s 0 + ((335) * s 6 * s 1 + ((-180) * s 6 * s 2 + ((-160) * s 6 * s 3 + ((-160) * s 6 * s 4 + ((-137) * s 6 * s 5 + ((349) * s 6 * s 6 + 0))))))) + 0))))))) = editedPoly05 s
  unfold editedPoly05
  ring

def editedS05 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 4) (x3 : Fin 5) (x4 : Fin 5) (x5 : Fin 6) (x6 : Fin 6) : Fin 7 → ℤ := ![2*(x0.val : ℤ)-1, 2*(x1.val : ℤ)-1, 2*(x2.val : ℤ)-3, 2*(x3.val : ℤ)-4, 2*(x4.val : ℤ)-4, 2*(x5.val : ℤ)-5, 2*(x6.val : ℤ)-5]
def editedProfile05 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 4) (x3 : Fin 5) (x4 : Fin 5) (x5 : Fin 6) (x6 : Fin 6) : Prop := editedPoly05 (editedS05 x0 x1 x2 x3 x4 x5 x6) = 15795

set_option maxRecDepth 8192 in
set_option maxHeartbeats 60000000 in
theorem editedProfile05_modular (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 4) : ∀ (x3 : Fin 5) (x4 : Fin 5) (x5 : Fin 6) (x6 : Fin 6),
    editedProfile05 x0 x1 x2 x3 x4 x5 x6 → ((2) * ((editedS05 x0 x1 x2 x3 x4 x5 x6) 0 * (editedS05 x0 x1 x2 x3 x4 x5 x6) 0) + (1) * ((editedS05 x0 x1 x2 x3 x4 x5 x6) 0 * (editedS05 x0 x1 x2 x3 x4 x5 x6) 1)) % 3 = 0 := by
  unfold editedProfile05
  fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem editedInverse05 : editedGram05 * groupedInverse editedLabel05 editedCoeff05 5265 =
    (105300 : ℤ) • (1 : ZMatrix 23) := by
  have h : ∀ i j : Fin 23, (editedGram05 * groupedInverse editedLabel05 editedCoeff05 5265) i j =
      ((105300 : ℤ) • (1 : ZMatrix 23)) i j := by
    intro i
    fin_cases i <;> decide +kernel
  ext i j
  exact h i j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem no_editedGram05 {A : ZMatrix 23} (hA : IsSign A) (hd : A.det ≠ 0)
    (hG : gram A = editedGram05) : False := by
  have h0 (j : Fin 23) := label_sum_domain (k := 1) editedLabel05 0 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h1 (j : Fin 23) := label_sum_domain (k := 1) editedLabel05 1 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h2 (j : Fin 23) := label_sum_domain (k := 3) editedLabel05 2 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h3 (j : Fin 23) := label_sum_domain (k := 4) editedLabel05 3 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h4 (j : Fin 23) := label_sum_domain (k := 4) editedLabel05 4 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h5 (j : Fin 23) := label_sum_domain (k := 5) editedLabel05 5 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h6 (j : Fin 23) := label_sum_domain (k := 5) editedLabel05 6 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  let x0 : Fin 23 → Fin 2 := fun j => Classical.choose (h0 j)
  let x1 : Fin 23 → Fin 2 := fun j => Classical.choose (h1 j)
  let x2 : Fin 23 → Fin 4 := fun j => Classical.choose (h2 j)
  let x3 : Fin 23 → Fin 5 := fun j => Classical.choose (h3 j)
  let x4 : Fin 23 → Fin 5 := fun j => Classical.choose (h4 j)
  let x5 : Fin 23 → Fin 6 := fun j => Classical.choose (h5 j)
  let x6 : Fin 23 → Fin 6 := fun j => Classical.choose (h6 j)
  have hx0 (j : Fin 23) : labelSum editedLabel05 (fun i => A i j) 0 = 2*((x0 j).val : ℤ)-1 := Classical.choose_spec (h0 j)
  have hx1 (j : Fin 23) : labelSum editedLabel05 (fun i => A i j) 1 = 2*((x1 j).val : ℤ)-1 := Classical.choose_spec (h1 j)
  have hx2 (j : Fin 23) : labelSum editedLabel05 (fun i => A i j) 2 = 2*((x2 j).val : ℤ)-3 := Classical.choose_spec (h2 j)
  have hx3 (j : Fin 23) : labelSum editedLabel05 (fun i => A i j) 3 = 2*((x3 j).val : ℤ)-4 := Classical.choose_spec (h3 j)
  have hx4 (j : Fin 23) : labelSum editedLabel05 (fun i => A i j) 4 = 2*((x4 j).val : ℤ)-4 := Classical.choose_spec (h4 j)
  have hx5 (j : Fin 23) : labelSum editedLabel05 (fun i => A i j) 5 = 2*((x5 j).val : ℤ)-5 := Classical.choose_spec (h5 j)
  have hx6 (j : Fin 23) : labelSum editedLabel05 (fun i => A i j) 6 = 2*((x6 j).val : ℤ)-5 := Classical.choose_spec (h6 j)
  have hp (j : Fin 23) : editedProfile05 (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) := by
    have he := grouped_profile_equation A editedLabel05 editedCoeff05 5265 hA hd (by rw [hG]; exact editedInverse05) j
    rw [editedQuad05_expansion] at he
    unfold editedPoly05 at he
    rw [hx0 j, hx1 j, hx2 j, hx3 j, hx4 j, hx5 j, hx6 j] at he
    exact he
  have hm0 := label_sum_moment A editedLabel05 0 0
  rw [hG] at hm0
  have hv0 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel05 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel05 k = 0), editedGram05 i k) = (23 : ℤ) := by decide +kernel
  rw [hv0] at hm0
  have hm1 := label_sum_moment A editedLabel05 0 1
  rw [hG] at hm1
  have hv1 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel05 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel05 k = 1), editedGram05 i k) = (-5 : ℤ) := by decide +kernel
  rw [hv1] at hm1
  let f : Fin 23 → Fin 2 → ℤ := fun j => ![labelSum editedLabel05 (fun i => A i j) 0 * labelSum editedLabel05 (fun i => A i j) 0, labelSum editedLabel05 (fun i => A i j) 0 * labelSum editedLabel05 (fun i => A i j) 1]
  have hm : ∀ i : Fin 2, (∑ j, f j i) = (![23, -5] : Fin 2 → ℤ) i := by
    intro i
    fin_cases i
    · exact hm0
    · exact hm1
  apply modular_moment_obstruction (![2, 1] : Fin 2 → ℤ) (![23, -5] : Fin 2 → ℤ) f hm
  · intro j
    have h := editedProfile05_modular (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (hp j)
    have hs : (∑ i : Fin 2, (![2, 1] : Fin 2 → ℤ) i * f j i) =
        (2) * (labelSum editedLabel05 (fun i => A i j) 0 * labelSum editedLabel05 (fun i => A i j) 0) + (1) * (labelSum editedLabel05 (fun i => A i j) 0 * labelSum editedLabel05 (fun i => A i j) 1) := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
      change ((2) * (labelSum editedLabel05 (fun i => A i j) 0 * labelSum editedLabel05 (fun i => A i j) 0) + ((1) * (labelSum editedLabel05 (fun i => A i j) 0 * labelSum editedLabel05 (fun i => A i j) 1) + 0)) = _
      ring
    rw [hs, hx0 j, hx1 j]
    exact h
  · norm_num [Fin.sum_univ_succ]

end Hadamard
