module

public import Hadamard.Bounds.GroupedInverse
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- R16 representative 7: [4, 4, 5, 5, 5], edited block pair [2, 2].
def editedLabel07 : Fin 23 → Fin 7 := ![2, 2, 2, 2, 3, 3, 3, 3, 0, 1, 4, 4, 4, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6]
def editedCoeff07 : ZMatrix 7 := !![1125, -1875, -750, -750, 1500, -675, -675; -1875, 1125, -750, -750, 1500, -675, -675; -750, -750, 1300, -700, -600, -630, -630; -750, -750, -700, 1300, -600, -630, -630; 1500, 1500, -600, -600, 1200, -540, -540; -675, -675, -630, -630, -540, 1233, -567; -675, -675, -630, -630, -540, -567, 1233]
def editedBlock07 : ZMatrix 7 := !![3, -1, -1, -1, 3, -1, -1; -1, 3, -1, -1, 3, -1, -1; -1, -1, 3, -1, -1, -1, -1; -1, -1, -1, 3, -1, -1, -1; 3, 3, -1, -1, 3, -1, -1; -1, -1, -1, -1, -1, 3, -1; -1, -1, -1, -1, -1, -1, 3]
def editedGram07 : ZMatrix 23 := Matrix.of fun i j =>
  if i = j then 23 else editedBlock07 (editedLabel07 i) (editedLabel07 j)

def editedPoly07 (s : Fin 7 → ℤ) : ℤ := (1125) * s 0 * s 0 + (-3750) * s 0 * s 1 + (-1500) * s 0 * s 2 + (-1500) * s 0 * s 3 + (3000) * s 0 * s 4 + (-1350) * s 0 * s 5 + (-1350) * s 0 * s 6 + (1125) * s 1 * s 1 + (-1500) * s 1 * s 2 + (-1500) * s 1 * s 3 + (3000) * s 1 * s 4 + (-1350) * s 1 * s 5 + (-1350) * s 1 * s 6 + (1300) * s 2 * s 2 + (-1400) * s 2 * s 3 + (-1200) * s 2 * s 4 + (-1260) * s 2 * s 5 + (-1260) * s 2 * s 6 + (1300) * s 3 * s 3 + (-1200) * s 3 * s 4 + (-1260) * s 3 * s 5 + (-1260) * s 3 * s 6 + (1200) * s 4 * s 4 + (-1080) * s 4 * s 5 + (-1080) * s 4 * s 6 + (1233) * s 5 * s 5 + (-1134) * s 5 * s 6 + (1233) * s 6 * s 6

theorem editedQuad07_expansion (s : Fin 7 → ℤ) : groupedQuad editedCoeff07 s = editedPoly07 s := by
  simp only [groupedQuad, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (((1125) * s 0 * s 0 + ((-1875) * s 0 * s 1 + ((-750) * s 0 * s 2 + ((-750) * s 0 * s 3 + ((1500) * s 0 * s 4 + ((-675) * s 0 * s 5 + ((-675) * s 0 * s 6 + 0))))))) + (((-1875) * s 1 * s 0 + ((1125) * s 1 * s 1 + ((-750) * s 1 * s 2 + ((-750) * s 1 * s 3 + ((1500) * s 1 * s 4 + ((-675) * s 1 * s 5 + ((-675) * s 1 * s 6 + 0))))))) + (((-750) * s 2 * s 0 + ((-750) * s 2 * s 1 + ((1300) * s 2 * s 2 + ((-700) * s 2 * s 3 + ((-600) * s 2 * s 4 + ((-630) * s 2 * s 5 + ((-630) * s 2 * s 6 + 0))))))) + (((-750) * s 3 * s 0 + ((-750) * s 3 * s 1 + ((-700) * s 3 * s 2 + ((1300) * s 3 * s 3 + ((-600) * s 3 * s 4 + ((-630) * s 3 * s 5 + ((-630) * s 3 * s 6 + 0))))))) + (((1500) * s 4 * s 0 + ((1500) * s 4 * s 1 + ((-600) * s 4 * s 2 + ((-600) * s 4 * s 3 + ((1200) * s 4 * s 4 + ((-540) * s 4 * s 5 + ((-540) * s 4 * s 6 + 0))))))) + (((-675) * s 5 * s 0 + ((-675) * s 5 * s 1 + ((-630) * s 5 * s 2 + ((-630) * s 5 * s 3 + ((-540) * s 5 * s 4 + ((1233) * s 5 * s 5 + ((-567) * s 5 * s 6 + 0))))))) + (((-675) * s 6 * s 0 + ((-675) * s 6 * s 1 + ((-630) * s 6 * s 2 + ((-630) * s 6 * s 3 + ((-540) * s 6 * s 4 + ((-567) * s 6 * s 5 + ((1233) * s 6 * s 6 + 0))))))) + 0))))))) = editedPoly07 s
  unfold editedPoly07
  ring

def editedS07 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 5) (x3 : Fin 5) (x4 : Fin 4) (x5 : Fin 6) (x6 : Fin 6) : Fin 7 → ℤ := ![2*(x0.val : ℤ)-1, 2*(x1.val : ℤ)-1, 2*(x2.val : ℤ)-4, 2*(x3.val : ℤ)-4, 2*(x4.val : ℤ)-3, 2*(x5.val : ℤ)-5, 2*(x6.val : ℤ)-5]
def editedProfile07 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 5) (x3 : Fin 5) (x4 : Fin 4) (x5 : Fin 6) (x6 : Fin 6) : Prop := editedPoly07 (editedS07 x0 x1 x2 x3 x4 x5 x6) = 54000

set_option maxRecDepth 8192 in
set_option maxHeartbeats 60000000 in
theorem editedProfile07_modular (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 5) : ∀ (x3 : Fin 5) (x4 : Fin 4) (x5 : Fin 6) (x6 : Fin 6),
    editedProfile07 x0 x1 x2 x3 x4 x5 x6 → ((1) * ((editedS07 x0 x1 x2 x3 x4 x5 x6) 0 * (editedS07 x0 x1 x2 x3 x4 x5 x6) 0)) % 3 = 0 := by
  unfold editedProfile07
  fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem editedInverse07 : editedGram07 * groupedInverse editedLabel07 editedCoeff07 18000 =
    (360000 : ℤ) • (1 : ZMatrix 23) := by
  have h : ∀ i j : Fin 23, (editedGram07 * groupedInverse editedLabel07 editedCoeff07 18000) i j =
      ((360000 : ℤ) • (1 : ZMatrix 23)) i j := by
    intro i
    fin_cases i <;> decide +kernel
  ext i j
  exact h i j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem no_editedGram07 {A : ZMatrix 23} (hA : IsSign A) (hd : A.det ≠ 0)
    (hG : gram A = editedGram07) : False := by
  have h0 (j : Fin 23) := label_sum_domain (k := 1) editedLabel07 0 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h1 (j : Fin 23) := label_sum_domain (k := 1) editedLabel07 1 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h2 (j : Fin 23) := label_sum_domain (k := 4) editedLabel07 2 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h3 (j : Fin 23) := label_sum_domain (k := 4) editedLabel07 3 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h4 (j : Fin 23) := label_sum_domain (k := 3) editedLabel07 4 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h5 (j : Fin 23) := label_sum_domain (k := 5) editedLabel07 5 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h6 (j : Fin 23) := label_sum_domain (k := 5) editedLabel07 6 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  let x0 : Fin 23 → Fin 2 := fun j => Classical.choose (h0 j)
  let x1 : Fin 23 → Fin 2 := fun j => Classical.choose (h1 j)
  let x2 : Fin 23 → Fin 5 := fun j => Classical.choose (h2 j)
  let x3 : Fin 23 → Fin 5 := fun j => Classical.choose (h3 j)
  let x4 : Fin 23 → Fin 4 := fun j => Classical.choose (h4 j)
  let x5 : Fin 23 → Fin 6 := fun j => Classical.choose (h5 j)
  let x6 : Fin 23 → Fin 6 := fun j => Classical.choose (h6 j)
  have hx0 (j : Fin 23) : labelSum editedLabel07 (fun i => A i j) 0 = 2*((x0 j).val : ℤ)-1 := Classical.choose_spec (h0 j)
  have hx1 (j : Fin 23) : labelSum editedLabel07 (fun i => A i j) 1 = 2*((x1 j).val : ℤ)-1 := Classical.choose_spec (h1 j)
  have hx2 (j : Fin 23) : labelSum editedLabel07 (fun i => A i j) 2 = 2*((x2 j).val : ℤ)-4 := Classical.choose_spec (h2 j)
  have hx3 (j : Fin 23) : labelSum editedLabel07 (fun i => A i j) 3 = 2*((x3 j).val : ℤ)-4 := Classical.choose_spec (h3 j)
  have hx4 (j : Fin 23) : labelSum editedLabel07 (fun i => A i j) 4 = 2*((x4 j).val : ℤ)-3 := Classical.choose_spec (h4 j)
  have hx5 (j : Fin 23) : labelSum editedLabel07 (fun i => A i j) 5 = 2*((x5 j).val : ℤ)-5 := Classical.choose_spec (h5 j)
  have hx6 (j : Fin 23) : labelSum editedLabel07 (fun i => A i j) 6 = 2*((x6 j).val : ℤ)-5 := Classical.choose_spec (h6 j)
  have hp (j : Fin 23) : editedProfile07 (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) := by
    have he := grouped_profile_equation A editedLabel07 editedCoeff07 18000 hA hd (by rw [hG]; exact editedInverse07) j
    rw [editedQuad07_expansion] at he
    unfold editedPoly07 at he
    rw [hx0 j, hx1 j, hx2 j, hx3 j, hx4 j, hx5 j, hx6 j] at he
    exact he
  have hm0 := label_sum_moment A editedLabel07 0 0
  rw [hG] at hm0
  have hv0 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel07 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel07 k = 0), editedGram07 i k) = (23 : ℤ) := by decide +kernel
  rw [hv0] at hm0
  let f : Fin 23 → Fin 1 → ℤ := fun j => ![labelSum editedLabel07 (fun i => A i j) 0 * labelSum editedLabel07 (fun i => A i j) 0]
  have hm : ∀ i : Fin 1, (∑ j, f j i) = (![23] : Fin 1 → ℤ) i := by
    intro i
    fin_cases i
    · exact hm0
  apply modular_moment_obstruction (![1] : Fin 1 → ℤ) (![23] : Fin 1 → ℤ) f hm
  · intro j
    have h := editedProfile07_modular (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (hp j)
    have hs : (∑ i : Fin 1, (![1] : Fin 1 → ℤ) i * f j i) =
        (1) * (labelSum editedLabel07 (fun i => A i j) 0 * labelSum editedLabel07 (fun i => A i j) 0) := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
      change ((1) * (labelSum editedLabel07 (fun i => A i j) 0 * labelSum editedLabel07 (fun i => A i j) 0) + 0) = _
      ring
    rw [hs, hx0 j]
    exact h
  · norm_num [Fin.sum_univ_succ]

end Hadamard
