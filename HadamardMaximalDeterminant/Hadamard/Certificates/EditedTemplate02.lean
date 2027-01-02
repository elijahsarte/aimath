module

public import Hadamard.Bounds.GroupedInverse
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- R16 representative 2: [1, 1, 2, 2, 8, 9], edited block pair [0, 1].
def editedLabel02 : Fin 23 → Fin 6 := ![0, 1, 2, 2, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5]
def editedCoeff02 : ZMatrix 6 := !![213, 213, -130, -130, -70, -65; 213, 213, -130, -130, -70, -65; -130, -130, 213, -130, -70, -65; -130, -130, -130, 213, -70, -65; -70, -70, -70, -70, 147, -35; -65, -65, -65, -65, -35, 139]
def editedBlock02 : ZMatrix 6 := !![3, 3, -1, -1, -1, -1; 3, 3, -1, -1, -1, -1; -1, -1, 3, -1, -1, -1; -1, -1, -1, 3, -1, -1; -1, -1, -1, -1, 3, -1; -1, -1, -1, -1, -1, 3]
def editedGram02 : ZMatrix 23 := Matrix.of fun i j =>
  if i = j then 23 else editedBlock02 (editedLabel02 i) (editedLabel02 j)

def editedPoly02 (s : Fin 6 → ℤ) : ℤ := (213) * s 0 * s 0 + (426) * s 0 * s 1 + (-260) * s 0 * s 2 + (-260) * s 0 * s 3 + (-140) * s 0 * s 4 + (-130) * s 0 * s 5 + (213) * s 1 * s 1 + (-260) * s 1 * s 2 + (-260) * s 1 * s 3 + (-140) * s 1 * s 4 + (-130) * s 1 * s 5 + (213) * s 2 * s 2 + (-260) * s 2 * s 3 + (-140) * s 2 * s 4 + (-130) * s 2 * s 5 + (213) * s 3 * s 3 + (-140) * s 3 * s 4 + (-130) * s 3 * s 5 + (147) * s 4 * s 4 + (-70) * s 4 * s 5 + (139) * s 5 * s 5

theorem editedQuad02_expansion (s : Fin 6 → ℤ) : groupedQuad editedCoeff02 s = editedPoly02 s := by
  simp only [groupedQuad, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (((213) * s 0 * s 0 + ((213) * s 0 * s 1 + ((-130) * s 0 * s 2 + ((-130) * s 0 * s 3 + ((-70) * s 0 * s 4 + ((-65) * s 0 * s 5 + 0)))))) + (((213) * s 1 * s 0 + ((213) * s 1 * s 1 + ((-130) * s 1 * s 2 + ((-130) * s 1 * s 3 + ((-70) * s 1 * s 4 + ((-65) * s 1 * s 5 + 0)))))) + (((-130) * s 2 * s 0 + ((-130) * s 2 * s 1 + ((213) * s 2 * s 2 + ((-130) * s 2 * s 3 + ((-70) * s 2 * s 4 + ((-65) * s 2 * s 5 + 0)))))) + (((-130) * s 3 * s 0 + ((-130) * s 3 * s 1 + ((-130) * s 3 * s 2 + ((213) * s 3 * s 3 + ((-70) * s 3 * s 4 + ((-65) * s 3 * s 5 + 0)))))) + (((-70) * s 4 * s 0 + ((-70) * s 4 * s 1 + ((-70) * s 4 * s 2 + ((-70) * s 4 * s 3 + ((147) * s 4 * s 4 + ((-35) * s 4 * s 5 + 0)))))) + (((-65) * s 5 * s 0 + ((-65) * s 5 * s 1 + ((-65) * s 5 * s 2 + ((-65) * s 5 * s 3 + ((-35) * s 5 * s 4 + ((139) * s 5 * s 5 + 0)))))) + 0)))))) = editedPoly02 s
  unfold editedPoly02
  ring

def editedS02 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 3) (x3 : Fin 3) (x4 : Fin 9) (x5 : Fin 10) : Fin 6 → ℤ := ![2*(x0.val : ℤ)-1, 2*(x1.val : ℤ)-1, 2*(x2.val : ℤ)-2, 2*(x3.val : ℤ)-2, 2*(x4.val : ℤ)-8, 2*(x5.val : ℤ)-9]
def editedProfile02 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 3) (x3 : Fin 3) (x4 : Fin 9) (x5 : Fin 10) : Prop := editedPoly02 (editedS02 x0 x1 x2 x3 x4 x5) = 7203

set_option maxRecDepth 8192 in
set_option maxHeartbeats 60000000 in
theorem editedProfile02_modular (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 3) : ∀ (x3 : Fin 3) (x4 : Fin 9) (x5 : Fin 10),
    editedProfile02 x0 x1 x2 x3 x4 x5 → ((2) * ((editedS02 x0 x1 x2 x3 x4 x5) 0 * (editedS02 x0 x1 x2 x3 x4 x5) 0) + (2) * ((editedS02 x0 x1 x2 x3 x4 x5) 0 * (editedS02 x0 x1 x2 x3 x4 x5) 1) + (1) * ((editedS02 x0 x1 x2 x3 x4 x5) 0 * (editedS02 x0 x1 x2 x3 x4 x5) 2)) % 3 = 0 := by
  unfold editedProfile02
  fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem editedInverse02 : editedGram02 * groupedInverse editedLabel02 editedCoeff02 2401 =
    (48020 : ℤ) • (1 : ZMatrix 23) := by
  have h : ∀ i j : Fin 23, (editedGram02 * groupedInverse editedLabel02 editedCoeff02 2401) i j =
      ((48020 : ℤ) • (1 : ZMatrix 23)) i j := by
    intro i
    fin_cases i <;> decide +kernel
  ext i j
  exact h i j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem no_editedGram02 {A : ZMatrix 23} (hA : IsSign A) (hd : A.det ≠ 0)
    (hG : gram A = editedGram02) : False := by
  have h0 (j : Fin 23) := label_sum_domain (k := 1) editedLabel02 0 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h1 (j : Fin 23) := label_sum_domain (k := 1) editedLabel02 1 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h2 (j : Fin 23) := label_sum_domain (k := 2) editedLabel02 2 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h3 (j : Fin 23) := label_sum_domain (k := 2) editedLabel02 3 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h4 (j : Fin 23) := label_sum_domain (k := 8) editedLabel02 4 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h5 (j : Fin 23) := label_sum_domain (k := 9) editedLabel02 5 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  let x0 : Fin 23 → Fin 2 := fun j => Classical.choose (h0 j)
  let x1 : Fin 23 → Fin 2 := fun j => Classical.choose (h1 j)
  let x2 : Fin 23 → Fin 3 := fun j => Classical.choose (h2 j)
  let x3 : Fin 23 → Fin 3 := fun j => Classical.choose (h3 j)
  let x4 : Fin 23 → Fin 9 := fun j => Classical.choose (h4 j)
  let x5 : Fin 23 → Fin 10 := fun j => Classical.choose (h5 j)
  have hx0 (j : Fin 23) : labelSum editedLabel02 (fun i => A i j) 0 = 2*((x0 j).val : ℤ)-1 := Classical.choose_spec (h0 j)
  have hx1 (j : Fin 23) : labelSum editedLabel02 (fun i => A i j) 1 = 2*((x1 j).val : ℤ)-1 := Classical.choose_spec (h1 j)
  have hx2 (j : Fin 23) : labelSum editedLabel02 (fun i => A i j) 2 = 2*((x2 j).val : ℤ)-2 := Classical.choose_spec (h2 j)
  have hx3 (j : Fin 23) : labelSum editedLabel02 (fun i => A i j) 3 = 2*((x3 j).val : ℤ)-2 := Classical.choose_spec (h3 j)
  have hx4 (j : Fin 23) : labelSum editedLabel02 (fun i => A i j) 4 = 2*((x4 j).val : ℤ)-8 := Classical.choose_spec (h4 j)
  have hx5 (j : Fin 23) : labelSum editedLabel02 (fun i => A i j) 5 = 2*((x5 j).val : ℤ)-9 := Classical.choose_spec (h5 j)
  have hp (j : Fin 23) : editedProfile02 (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) := by
    have he := grouped_profile_equation A editedLabel02 editedCoeff02 2401 hA hd (by rw [hG]; exact editedInverse02) j
    rw [editedQuad02_expansion] at he
    unfold editedPoly02 at he
    rw [hx0 j, hx1 j, hx2 j, hx3 j, hx4 j, hx5 j] at he
    exact he
  have hm0 := label_sum_moment A editedLabel02 0 0
  rw [hG] at hm0
  have hv0 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel02 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel02 k = 0), editedGram02 i k) = (23 : ℤ) := by decide +kernel
  rw [hv0] at hm0
  have hm1 := label_sum_moment A editedLabel02 0 1
  rw [hG] at hm1
  have hv1 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel02 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel02 k = 1), editedGram02 i k) = (3 : ℤ) := by decide +kernel
  rw [hv1] at hm1
  have hm2 := label_sum_moment A editedLabel02 0 2
  rw [hG] at hm2
  have hv2 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel02 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel02 k = 2), editedGram02 i k) = (-2 : ℤ) := by decide +kernel
  rw [hv2] at hm2
  let f : Fin 23 → Fin 3 → ℤ := fun j => ![labelSum editedLabel02 (fun i => A i j) 0 * labelSum editedLabel02 (fun i => A i j) 0, labelSum editedLabel02 (fun i => A i j) 0 * labelSum editedLabel02 (fun i => A i j) 1, labelSum editedLabel02 (fun i => A i j) 0 * labelSum editedLabel02 (fun i => A i j) 2]
  have hm : ∀ i : Fin 3, (∑ j, f j i) = (![23, 3, -2] : Fin 3 → ℤ) i := by
    intro i
    fin_cases i
    · exact hm0
    · exact hm1
    · exact hm2
  apply modular_moment_obstruction (![2, 2, 1] : Fin 3 → ℤ) (![23, 3, -2] : Fin 3 → ℤ) f hm
  · intro j
    have h := editedProfile02_modular (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (hp j)
    have hs : (∑ i : Fin 3, (![2, 2, 1] : Fin 3 → ℤ) i * f j i) =
        (2) * (labelSum editedLabel02 (fun i => A i j) 0 * labelSum editedLabel02 (fun i => A i j) 0) + (2) * (labelSum editedLabel02 (fun i => A i j) 0 * labelSum editedLabel02 (fun i => A i j) 1) + (1) * (labelSum editedLabel02 (fun i => A i j) 0 * labelSum editedLabel02 (fun i => A i j) 2) := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
      change ((2) * (labelSum editedLabel02 (fun i => A i j) 0 * labelSum editedLabel02 (fun i => A i j) 0) + ((2) * (labelSum editedLabel02 (fun i => A i j) 0 * labelSum editedLabel02 (fun i => A i j) 1) + ((1) * (labelSum editedLabel02 (fun i => A i j) 0 * labelSum editedLabel02 (fun i => A i j) 2) + 0))) = _
      ring
    rw [hs, hx0 j, hx1 j, hx2 j]
    exact h
  · norm_num [Fin.sum_univ_succ]

end Hadamard
