module

public import Hadamard.Bounds.GroupedInverse
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- R16 representative 13: [1, 2, 4, 4, 6, 6], edited block pair [4, 5].
def editedLabel13 : Fin 23 → Fin 8 := ![2, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0, 6, 6, 6, 6, 6, 1, 7, 7, 7, 7, 7]
def editedCoeff13 : ZMatrix 8 := !![175, -1850, -525, -450, -350, -350, 545, -130; -1850, 175, -525, -450, -350, -350, -130, 545; -525, -525, 675, -675, -525, -525, -420, -420; -450, -450, -675, 675, -450, -450, -360, -360; -350, -350, -525, -450, 625, -350, -280, -280; -350, -350, -525, -450, -350, 625, -280, -280; 545, -130, -420, -360, -280, -280, 571, -239; -130, 545, -420, -360, -280, -280, -239, 571]
def editedBlock13 : ZMatrix 8 := !![3, -5, -1, -1, -1, -1, 3, -1; -5, 3, -1, -1, -1, -1, -1, 3; -1, -1, 3, -1, -1, -1, -1, -1; -1, -1, -1, 3, -1, -1, -1, -1; -1, -1, -1, -1, 3, -1, -1, -1; -1, -1, -1, -1, -1, 3, -1, -1; 3, -1, -1, -1, -1, -1, 3, -1; -1, 3, -1, -1, -1, -1, -1, 3]
def editedGram13 : ZMatrix 23 := Matrix.of fun i j =>
  if i = j then 23 else editedBlock13 (editedLabel13 i) (editedLabel13 j)

def editedPoly13 (s : Fin 8 → ℤ) : ℤ := (175) * s 0 * s 0 + (-3700) * s 0 * s 1 + (-1050) * s 0 * s 2 + (-900) * s 0 * s 3 + (-700) * s 0 * s 4 + (-700) * s 0 * s 5 + (1090) * s 0 * s 6 + (-260) * s 0 * s 7 + (175) * s 1 * s 1 + (-1050) * s 1 * s 2 + (-900) * s 1 * s 3 + (-700) * s 1 * s 4 + (-700) * s 1 * s 5 + (-260) * s 1 * s 6 + (1090) * s 1 * s 7 + (675) * s 2 * s 2 + (-1350) * s 2 * s 3 + (-1050) * s 2 * s 4 + (-1050) * s 2 * s 5 + (-840) * s 2 * s 6 + (-840) * s 2 * s 7 + (675) * s 3 * s 3 + (-900) * s 3 * s 4 + (-900) * s 3 * s 5 + (-720) * s 3 * s 6 + (-720) * s 3 * s 7 + (625) * s 4 * s 4 + (-700) * s 4 * s 5 + (-560) * s 4 * s 6 + (-560) * s 4 * s 7 + (625) * s 5 * s 5 + (-560) * s 5 * s 6 + (-560) * s 5 * s 7 + (571) * s 6 * s 6 + (-478) * s 6 * s 7 + (571) * s 7 * s 7

theorem editedQuad13_expansion (s : Fin 8 → ℤ) : groupedQuad editedCoeff13 s = editedPoly13 s := by
  simp only [groupedQuad, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (((175) * s 0 * s 0 + ((-1850) * s 0 * s 1 + ((-525) * s 0 * s 2 + ((-450) * s 0 * s 3 + ((-350) * s 0 * s 4 + ((-350) * s 0 * s 5 + ((545) * s 0 * s 6 + ((-130) * s 0 * s 7 + 0)))))))) + (((-1850) * s 1 * s 0 + ((175) * s 1 * s 1 + ((-525) * s 1 * s 2 + ((-450) * s 1 * s 3 + ((-350) * s 1 * s 4 + ((-350) * s 1 * s 5 + ((-130) * s 1 * s 6 + ((545) * s 1 * s 7 + 0)))))))) + (((-525) * s 2 * s 0 + ((-525) * s 2 * s 1 + ((675) * s 2 * s 2 + ((-675) * s 2 * s 3 + ((-525) * s 2 * s 4 + ((-525) * s 2 * s 5 + ((-420) * s 2 * s 6 + ((-420) * s 2 * s 7 + 0)))))))) + (((-450) * s 3 * s 0 + ((-450) * s 3 * s 1 + ((-675) * s 3 * s 2 + ((675) * s 3 * s 3 + ((-450) * s 3 * s 4 + ((-450) * s 3 * s 5 + ((-360) * s 3 * s 6 + ((-360) * s 3 * s 7 + 0)))))))) + (((-350) * s 4 * s 0 + ((-350) * s 4 * s 1 + ((-525) * s 4 * s 2 + ((-450) * s 4 * s 3 + ((625) * s 4 * s 4 + ((-350) * s 4 * s 5 + ((-280) * s 4 * s 6 + ((-280) * s 4 * s 7 + 0)))))))) + (((-350) * s 5 * s 0 + ((-350) * s 5 * s 1 + ((-525) * s 5 * s 2 + ((-450) * s 5 * s 3 + ((-350) * s 5 * s 4 + ((625) * s 5 * s 5 + ((-280) * s 5 * s 6 + ((-280) * s 5 * s 7 + 0)))))))) + (((545) * s 6 * s 0 + ((-130) * s 6 * s 1 + ((-420) * s 6 * s 2 + ((-360) * s 6 * s 3 + ((-280) * s 6 * s 4 + ((-280) * s 6 * s 5 + ((571) * s 6 * s 6 + ((-239) * s 6 * s 7 + 0)))))))) + (((-130) * s 7 * s 0 + ((545) * s 7 * s 1 + ((-420) * s 7 * s 2 + ((-360) * s 7 * s 3 + ((-280) * s 7 * s 4 + ((-280) * s 7 * s 5 + ((-239) * s 7 * s 6 + ((571) * s 7 * s 7 + 0)))))))) + 0)))))))) = editedPoly13 s
  unfold editedPoly13
  ring

def editedS13 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 3) (x4 : Fin 5) (x5 : Fin 5) (x6 : Fin 6) (x7 : Fin 6) : Fin 8 → ℤ := ![2*(x0.val : ℤ)-1, 2*(x1.val : ℤ)-1, 2*(x2.val : ℤ)-1, 2*(x3.val : ℤ)-2, 2*(x4.val : ℤ)-4, 2*(x5.val : ℤ)-4, 2*(x6.val : ℤ)-5, 2*(x7.val : ℤ)-5]
def editedProfile13 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 3) (x4 : Fin 5) (x5 : Fin 5) (x6 : Fin 6) (x7 : Fin 6) : Prop := editedPoly13 (editedS13 x0 x1 x2 x3 x4 x5 x6 x7) = 26325

set_option maxRecDepth 8192 in
set_option maxHeartbeats 60000000 in
theorem editedProfile13_modular (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) : ∀ (x3 : Fin 3) (x4 : Fin 5) (x5 : Fin 5) (x6 : Fin 6) (x7 : Fin 6),
    editedProfile13 x0 x1 x2 x3 x4 x5 x6 x7 → ((2) * ((editedS13 x0 x1 x2 x3 x4 x5 x6 x7) 0 * (editedS13 x0 x1 x2 x3 x4 x5 x6 x7) 0) + (1) * ((editedS13 x0 x1 x2 x3 x4 x5 x6 x7) 0 * (editedS13 x0 x1 x2 x3 x4 x5 x6 x7) 1)) % 3 = 0 := by
  unfold editedProfile13
  fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem editedInverse13 : editedGram13 * groupedInverse editedLabel13 editedCoeff13 8775 =
    (175500 : ℤ) • (1 : ZMatrix 23) := by
  have h : ∀ i j : Fin 23, (editedGram13 * groupedInverse editedLabel13 editedCoeff13 8775) i j =
      ((175500 : ℤ) • (1 : ZMatrix 23)) i j := by
    intro i
    fin_cases i <;> decide +kernel
  ext i j
  exact h i j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem no_editedGram13 {A : ZMatrix 23} (hA : IsSign A) (hd : A.det ≠ 0)
    (hG : gram A = editedGram13) : False := by
  have h0 (j : Fin 23) := label_sum_domain (k := 1) editedLabel13 0 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h1 (j : Fin 23) := label_sum_domain (k := 1) editedLabel13 1 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h2 (j : Fin 23) := label_sum_domain (k := 1) editedLabel13 2 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h3 (j : Fin 23) := label_sum_domain (k := 2) editedLabel13 3 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h4 (j : Fin 23) := label_sum_domain (k := 4) editedLabel13 4 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h5 (j : Fin 23) := label_sum_domain (k := 4) editedLabel13 5 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h6 (j : Fin 23) := label_sum_domain (k := 5) editedLabel13 6 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h7 (j : Fin 23) := label_sum_domain (k := 5) editedLabel13 7 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  let x0 : Fin 23 → Fin 2 := fun j => Classical.choose (h0 j)
  let x1 : Fin 23 → Fin 2 := fun j => Classical.choose (h1 j)
  let x2 : Fin 23 → Fin 2 := fun j => Classical.choose (h2 j)
  let x3 : Fin 23 → Fin 3 := fun j => Classical.choose (h3 j)
  let x4 : Fin 23 → Fin 5 := fun j => Classical.choose (h4 j)
  let x5 : Fin 23 → Fin 5 := fun j => Classical.choose (h5 j)
  let x6 : Fin 23 → Fin 6 := fun j => Classical.choose (h6 j)
  let x7 : Fin 23 → Fin 6 := fun j => Classical.choose (h7 j)
  have hx0 (j : Fin 23) : labelSum editedLabel13 (fun i => A i j) 0 = 2*((x0 j).val : ℤ)-1 := Classical.choose_spec (h0 j)
  have hx1 (j : Fin 23) : labelSum editedLabel13 (fun i => A i j) 1 = 2*((x1 j).val : ℤ)-1 := Classical.choose_spec (h1 j)
  have hx2 (j : Fin 23) : labelSum editedLabel13 (fun i => A i j) 2 = 2*((x2 j).val : ℤ)-1 := Classical.choose_spec (h2 j)
  have hx3 (j : Fin 23) : labelSum editedLabel13 (fun i => A i j) 3 = 2*((x3 j).val : ℤ)-2 := Classical.choose_spec (h3 j)
  have hx4 (j : Fin 23) : labelSum editedLabel13 (fun i => A i j) 4 = 2*((x4 j).val : ℤ)-4 := Classical.choose_spec (h4 j)
  have hx5 (j : Fin 23) : labelSum editedLabel13 (fun i => A i j) 5 = 2*((x5 j).val : ℤ)-4 := Classical.choose_spec (h5 j)
  have hx6 (j : Fin 23) : labelSum editedLabel13 (fun i => A i j) 6 = 2*((x6 j).val : ℤ)-5 := Classical.choose_spec (h6 j)
  have hx7 (j : Fin 23) : labelSum editedLabel13 (fun i => A i j) 7 = 2*((x7 j).val : ℤ)-5 := Classical.choose_spec (h7 j)
  have hp (j : Fin 23) : editedProfile13 (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (x7 j) := by
    have he := grouped_profile_equation A editedLabel13 editedCoeff13 8775 hA hd (by rw [hG]; exact editedInverse13) j
    rw [editedQuad13_expansion] at he
    unfold editedPoly13 at he
    rw [hx0 j, hx1 j, hx2 j, hx3 j, hx4 j, hx5 j, hx6 j, hx7 j] at he
    exact he
  have hm0 := label_sum_moment A editedLabel13 0 0
  rw [hG] at hm0
  have hv0 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel13 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel13 k = 0), editedGram13 i k) = (23 : ℤ) := by decide +kernel
  rw [hv0] at hm0
  have hm1 := label_sum_moment A editedLabel13 0 1
  rw [hG] at hm1
  have hv1 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel13 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel13 k = 1), editedGram13 i k) = (-5 : ℤ) := by decide +kernel
  rw [hv1] at hm1
  let f : Fin 23 → Fin 2 → ℤ := fun j => ![labelSum editedLabel13 (fun i => A i j) 0 * labelSum editedLabel13 (fun i => A i j) 0, labelSum editedLabel13 (fun i => A i j) 0 * labelSum editedLabel13 (fun i => A i j) 1]
  have hm : ∀ i : Fin 2, (∑ j, f j i) = (![23, -5] : Fin 2 → ℤ) i := by
    intro i
    fin_cases i
    · exact hm0
    · exact hm1
  apply modular_moment_obstruction (![2, 1] : Fin 2 → ℤ) (![23, -5] : Fin 2 → ℤ) f hm
  · intro j
    have h := editedProfile13_modular (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (x7 j) (hp j)
    have hs : (∑ i : Fin 2, (![2, 1] : Fin 2 → ℤ) i * f j i) =
        (2) * (labelSum editedLabel13 (fun i => A i j) 0 * labelSum editedLabel13 (fun i => A i j) 0) + (1) * (labelSum editedLabel13 (fun i => A i j) 0 * labelSum editedLabel13 (fun i => A i j) 1) := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
      change ((2) * (labelSum editedLabel13 (fun i => A i j) 0 * labelSum editedLabel13 (fun i => A i j) 0) + ((1) * (labelSum editedLabel13 (fun i => A i j) 0 * labelSum editedLabel13 (fun i => A i j) 1) + 0)) = _
      ring
    rw [hs, hx0 j, hx1 j]
    exact h
  · norm_num [Fin.sum_univ_succ]

end Hadamard
