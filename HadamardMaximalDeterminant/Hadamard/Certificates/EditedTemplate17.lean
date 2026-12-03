module

public import Hadamard.Bounds.GroupedInverse
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- R16 representative 17: [1, 1, 1, 1, 2, 3, 3, 11], edited block pair [4, 4].
def editedLabel17 : Fin 23 → Fin 9 := ![2, 3, 4, 5, 0, 1, 6, 6, 6, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8]
def editedCoeff17 : ZMatrix 9 := !![28, -32, -32, -32, -32, -32, -24, -24, -12; -32, 28, -32, -32, -32, -32, -24, -24, -12; -32, -32, 28, -32, -32, -32, -24, -24, -12; -32, -32, -32, 28, -32, -32, -24, -24, -12; -32, -32, -32, -32, 28, -32, -24, -24, -12; -32, -32, -32, -32, -32, 28, -24, -24, -12; -24, -24, -24, -24, -24, -24, 27, -18, -9; -24, -24, -24, -24, -24, -24, -18, 27, -9; -12, -12, -12, -12, -12, -12, -9, -9, 18]
def editedBlock17 : ZMatrix 9 := !![3, -1, -1, -1, -1, -1, -1, -1, -1; -1, 3, -1, -1, -1, -1, -1, -1, -1; -1, -1, 3, -1, -1, -1, -1, -1, -1; -1, -1, -1, 3, -1, -1, -1, -1, -1; -1, -1, -1, -1, 3, -1, -1, -1, -1; -1, -1, -1, -1, -1, 3, -1, -1, -1; -1, -1, -1, -1, -1, -1, 3, -1, -1; -1, -1, -1, -1, -1, -1, -1, 3, -1; -1, -1, -1, -1, -1, -1, -1, -1, 3]
def editedGram17 : ZMatrix 23 := Matrix.of fun i j =>
  if i = j then 23 else editedBlock17 (editedLabel17 i) (editedLabel17 j)

def editedPoly17 (s : Fin 9 → ℤ) : ℤ := (28) * s 0 * s 0 + (-64) * s 0 * s 1 + (-64) * s 0 * s 2 + (-64) * s 0 * s 3 + (-64) * s 0 * s 4 + (-64) * s 0 * s 5 + (-48) * s 0 * s 6 + (-48) * s 0 * s 7 + (-24) * s 0 * s 8 + (28) * s 1 * s 1 + (-64) * s 1 * s 2 + (-64) * s 1 * s 3 + (-64) * s 1 * s 4 + (-64) * s 1 * s 5 + (-48) * s 1 * s 6 + (-48) * s 1 * s 7 + (-24) * s 1 * s 8 + (28) * s 2 * s 2 + (-64) * s 2 * s 3 + (-64) * s 2 * s 4 + (-64) * s 2 * s 5 + (-48) * s 2 * s 6 + (-48) * s 2 * s 7 + (-24) * s 2 * s 8 + (28) * s 3 * s 3 + (-64) * s 3 * s 4 + (-64) * s 3 * s 5 + (-48) * s 3 * s 6 + (-48) * s 3 * s 7 + (-24) * s 3 * s 8 + (28) * s 4 * s 4 + (-64) * s 4 * s 5 + (-48) * s 4 * s 6 + (-48) * s 4 * s 7 + (-24) * s 4 * s 8 + (28) * s 5 * s 5 + (-48) * s 5 * s 6 + (-48) * s 5 * s 7 + (-24) * s 5 * s 8 + (27) * s 6 * s 6 + (-36) * s 6 * s 7 + (-18) * s 6 * s 8 + (27) * s 7 * s 7 + (-18) * s 7 * s 8 + (18) * s 8 * s 8

theorem editedQuad17_expansion (s : Fin 9 → ℤ) : groupedQuad editedCoeff17 s = editedPoly17 s := by
  simp only [groupedQuad, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (((28) * s 0 * s 0 + ((-32) * s 0 * s 1 + ((-32) * s 0 * s 2 + ((-32) * s 0 * s 3 + ((-32) * s 0 * s 4 + ((-32) * s 0 * s 5 + ((-24) * s 0 * s 6 + ((-24) * s 0 * s 7 + ((-12) * s 0 * s 8 + 0))))))))) + (((-32) * s 1 * s 0 + ((28) * s 1 * s 1 + ((-32) * s 1 * s 2 + ((-32) * s 1 * s 3 + ((-32) * s 1 * s 4 + ((-32) * s 1 * s 5 + ((-24) * s 1 * s 6 + ((-24) * s 1 * s 7 + ((-12) * s 1 * s 8 + 0))))))))) + (((-32) * s 2 * s 0 + ((-32) * s 2 * s 1 + ((28) * s 2 * s 2 + ((-32) * s 2 * s 3 + ((-32) * s 2 * s 4 + ((-32) * s 2 * s 5 + ((-24) * s 2 * s 6 + ((-24) * s 2 * s 7 + ((-12) * s 2 * s 8 + 0))))))))) + (((-32) * s 3 * s 0 + ((-32) * s 3 * s 1 + ((-32) * s 3 * s 2 + ((28) * s 3 * s 3 + ((-32) * s 3 * s 4 + ((-32) * s 3 * s 5 + ((-24) * s 3 * s 6 + ((-24) * s 3 * s 7 + ((-12) * s 3 * s 8 + 0))))))))) + (((-32) * s 4 * s 0 + ((-32) * s 4 * s 1 + ((-32) * s 4 * s 2 + ((-32) * s 4 * s 3 + ((28) * s 4 * s 4 + ((-32) * s 4 * s 5 + ((-24) * s 4 * s 6 + ((-24) * s 4 * s 7 + ((-12) * s 4 * s 8 + 0))))))))) + (((-32) * s 5 * s 0 + ((-32) * s 5 * s 1 + ((-32) * s 5 * s 2 + ((-32) * s 5 * s 3 + ((-32) * s 5 * s 4 + ((28) * s 5 * s 5 + ((-24) * s 5 * s 6 + ((-24) * s 5 * s 7 + ((-12) * s 5 * s 8 + 0))))))))) + (((-24) * s 6 * s 0 + ((-24) * s 6 * s 1 + ((-24) * s 6 * s 2 + ((-24) * s 6 * s 3 + ((-24) * s 6 * s 4 + ((-24) * s 6 * s 5 + ((27) * s 6 * s 6 + ((-18) * s 6 * s 7 + ((-9) * s 6 * s 8 + 0))))))))) + (((-24) * s 7 * s 0 + ((-24) * s 7 * s 1 + ((-24) * s 7 * s 2 + ((-24) * s 7 * s 3 + ((-24) * s 7 * s 4 + ((-24) * s 7 * s 5 + ((-18) * s 7 * s 6 + ((27) * s 7 * s 7 + ((-9) * s 7 * s 8 + 0))))))))) + (((-12) * s 8 * s 0 + ((-12) * s 8 * s 1 + ((-12) * s 8 * s 2 + ((-12) * s 8 * s 3 + ((-12) * s 8 * s 4 + ((-12) * s 8 * s 5 + ((-9) * s 8 * s 6 + ((-9) * s 8 * s 7 + ((18) * s 8 * s 8 + 0))))))))) + 0))))))))) = editedPoly17 s
  unfold editedPoly17
  ring

def editedS17 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 2) (x4 : Fin 2) (x5 : Fin 2) (x6 : Fin 4) (x7 : Fin 4) (x8 : Fin 12) : Fin 9 → ℤ := ![2*(x0.val : ℤ)-1, 2*(x1.val : ℤ)-1, 2*(x2.val : ℤ)-1, 2*(x3.val : ℤ)-1, 2*(x4.val : ℤ)-1, 2*(x5.val : ℤ)-1, 2*(x6.val : ℤ)-3, 2*(x7.val : ℤ)-3, 2*(x8.val : ℤ)-11]
def editedProfile17 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 2) (x4 : Fin 2) (x5 : Fin 2) (x6 : Fin 4) (x7 : Fin 4) (x8 : Fin 12) : Prop := editedPoly17 (editedS17 x0 x1 x2 x3 x4 x5 x6 x7 x8) = 1080

set_option maxRecDepth 8192 in
set_option maxHeartbeats 60000000 in
theorem editedProfile17_modular (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) : ∀ (x3 : Fin 2) (x4 : Fin 2) (x5 : Fin 2) (x6 : Fin 4) (x7 : Fin 4) (x8 : Fin 12),
    editedProfile17 x0 x1 x2 x3 x4 x5 x6 x7 x8 → ((2) * ((editedS17 x0 x1 x2 x3 x4 x5 x6 x7 x8) 0 * (editedS17 x0 x1 x2 x3 x4 x5 x6 x7 x8) 0) + (1) * ((editedS17 x0 x1 x2 x3 x4 x5 x6 x7 x8) 0 * (editedS17 x0 x1 x2 x3 x4 x5 x6 x7 x8) 8)) % 3 = 0 := by
  unfold editedProfile17
  fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem editedInverse17 : editedGram17 * groupedInverse editedLabel17 editedCoeff17 360 =
    (7200 : ℤ) • (1 : ZMatrix 23) := by
  have h : ∀ i j : Fin 23, (editedGram17 * groupedInverse editedLabel17 editedCoeff17 360) i j =
      ((7200 : ℤ) • (1 : ZMatrix 23)) i j := by
    intro i
    fin_cases i <;> decide +kernel
  ext i j
  exact h i j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem no_editedGram17 {A : ZMatrix 23} (hA : IsSign A) (hd : A.det ≠ 0)
    (hG : gram A = editedGram17) : False := by
  have h0 (j : Fin 23) := label_sum_domain (k := 1) editedLabel17 0 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h1 (j : Fin 23) := label_sum_domain (k := 1) editedLabel17 1 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h2 (j : Fin 23) := label_sum_domain (k := 1) editedLabel17 2 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h3 (j : Fin 23) := label_sum_domain (k := 1) editedLabel17 3 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h4 (j : Fin 23) := label_sum_domain (k := 1) editedLabel17 4 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h5 (j : Fin 23) := label_sum_domain (k := 1) editedLabel17 5 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h6 (j : Fin 23) := label_sum_domain (k := 3) editedLabel17 6 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h7 (j : Fin 23) := label_sum_domain (k := 3) editedLabel17 7 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h8 (j : Fin 23) := label_sum_domain (k := 11) editedLabel17 8 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  let x0 : Fin 23 → Fin 2 := fun j => Classical.choose (h0 j)
  let x1 : Fin 23 → Fin 2 := fun j => Classical.choose (h1 j)
  let x2 : Fin 23 → Fin 2 := fun j => Classical.choose (h2 j)
  let x3 : Fin 23 → Fin 2 := fun j => Classical.choose (h3 j)
  let x4 : Fin 23 → Fin 2 := fun j => Classical.choose (h4 j)
  let x5 : Fin 23 → Fin 2 := fun j => Classical.choose (h5 j)
  let x6 : Fin 23 → Fin 4 := fun j => Classical.choose (h6 j)
  let x7 : Fin 23 → Fin 4 := fun j => Classical.choose (h7 j)
  let x8 : Fin 23 → Fin 12 := fun j => Classical.choose (h8 j)
  have hx0 (j : Fin 23) : labelSum editedLabel17 (fun i => A i j) 0 = 2*((x0 j).val : ℤ)-1 := Classical.choose_spec (h0 j)
  have hx1 (j : Fin 23) : labelSum editedLabel17 (fun i => A i j) 1 = 2*((x1 j).val : ℤ)-1 := Classical.choose_spec (h1 j)
  have hx2 (j : Fin 23) : labelSum editedLabel17 (fun i => A i j) 2 = 2*((x2 j).val : ℤ)-1 := Classical.choose_spec (h2 j)
  have hx3 (j : Fin 23) : labelSum editedLabel17 (fun i => A i j) 3 = 2*((x3 j).val : ℤ)-1 := Classical.choose_spec (h3 j)
  have hx4 (j : Fin 23) : labelSum editedLabel17 (fun i => A i j) 4 = 2*((x4 j).val : ℤ)-1 := Classical.choose_spec (h4 j)
  have hx5 (j : Fin 23) : labelSum editedLabel17 (fun i => A i j) 5 = 2*((x5 j).val : ℤ)-1 := Classical.choose_spec (h5 j)
  have hx6 (j : Fin 23) : labelSum editedLabel17 (fun i => A i j) 6 = 2*((x6 j).val : ℤ)-3 := Classical.choose_spec (h6 j)
  have hx7 (j : Fin 23) : labelSum editedLabel17 (fun i => A i j) 7 = 2*((x7 j).val : ℤ)-3 := Classical.choose_spec (h7 j)
  have hx8 (j : Fin 23) : labelSum editedLabel17 (fun i => A i j) 8 = 2*((x8 j).val : ℤ)-11 := Classical.choose_spec (h8 j)
  have hp (j : Fin 23) : editedProfile17 (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (x7 j) (x8 j) := by
    have he := grouped_profile_equation A editedLabel17 editedCoeff17 360 hA hd (by rw [hG]; exact editedInverse17) j
    rw [editedQuad17_expansion] at he
    unfold editedPoly17 at he
    rw [hx0 j, hx1 j, hx2 j, hx3 j, hx4 j, hx5 j, hx6 j, hx7 j, hx8 j] at he
    exact he
  have hm0 := label_sum_moment A editedLabel17 0 0
  rw [hG] at hm0
  have hv0 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel17 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel17 k = 0), editedGram17 i k) = (23 : ℤ) := by decide +kernel
  rw [hv0] at hm0
  have hm1 := label_sum_moment A editedLabel17 0 8
  rw [hG] at hm1
  have hv1 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel17 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel17 k = 8), editedGram17 i k) = (-11 : ℤ) := by decide +kernel
  rw [hv1] at hm1
  let f : Fin 23 → Fin 2 → ℤ := fun j => ![labelSum editedLabel17 (fun i => A i j) 0 * labelSum editedLabel17 (fun i => A i j) 0, labelSum editedLabel17 (fun i => A i j) 0 * labelSum editedLabel17 (fun i => A i j) 8]
  have hm : ∀ i : Fin 2, (∑ j, f j i) = (![23, -11] : Fin 2 → ℤ) i := by
    intro i
    fin_cases i
    · exact hm0
    · exact hm1
  apply modular_moment_obstruction (![2, 1] : Fin 2 → ℤ) (![23, -11] : Fin 2 → ℤ) f hm
  · intro j
    have h := editedProfile17_modular (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (x7 j) (x8 j) (hp j)
    have hs : (∑ i : Fin 2, (![2, 1] : Fin 2 → ℤ) i * f j i) =
        (2) * (labelSum editedLabel17 (fun i => A i j) 0 * labelSum editedLabel17 (fun i => A i j) 0) + (1) * (labelSum editedLabel17 (fun i => A i j) 0 * labelSum editedLabel17 (fun i => A i j) 8) := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
      change ((2) * (labelSum editedLabel17 (fun i => A i j) 0 * labelSum editedLabel17 (fun i => A i j) 0) + ((1) * (labelSum editedLabel17 (fun i => A i j) 0 * labelSum editedLabel17 (fun i => A i j) 8) + 0)) = _
      ring
    rw [hs, hx0 j, hx8 j]
    exact h
  · norm_num [Fin.sum_univ_succ]

end Hadamard
