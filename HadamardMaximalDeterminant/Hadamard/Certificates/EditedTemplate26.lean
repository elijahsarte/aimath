module

public import Hadamard.Bounds.GroupedInverse
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- R16 representative 26: [1, 1, 2, 4, 5, 5, 5], edited block pair [2, 2].
def editedLabel26 : Fin 23 → Fin 8 := ![2, 3, 0, 1, 4, 4, 4, 4, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7]
def editedCoeff26 : ZMatrix 8 := !![50, -75, -75, -75, -50, -45, -45, -45; -75, 50, -75, -75, -50, -45, -45, -45; -75, -75, 50, -75, -50, -45, -45, -45; -75, -75, -75, 50, -50, -45, -45, -45; -50, -50, -50, -50, 50, -30, -30, -30; -45, -45, -45, -45, -30, 48, -27, -27; -45, -45, -45, -45, -30, -27, 48, -27; -45, -45, -45, -45, -30, -27, -27, 48]
def editedBlock26 : ZMatrix 8 := !![3, -1, -1, -1, -1, -1, -1, -1; -1, 3, -1, -1, -1, -1, -1, -1; -1, -1, 3, -1, -1, -1, -1, -1; -1, -1, -1, 3, -1, -1, -1, -1; -1, -1, -1, -1, 3, -1, -1, -1; -1, -1, -1, -1, -1, 3, -1, -1; -1, -1, -1, -1, -1, -1, 3, -1; -1, -1, -1, -1, -1, -1, -1, 3]
def editedGram26 : ZMatrix 23 := Matrix.of fun i j =>
  if i = j then 23 else editedBlock26 (editedLabel26 i) (editedLabel26 j)

def editedPoly26 (s : Fin 8 → ℤ) : ℤ := (50) * s 0 * s 0 + (-150) * s 0 * s 1 + (-150) * s 0 * s 2 + (-150) * s 0 * s 3 + (-100) * s 0 * s 4 + (-90) * s 0 * s 5 + (-90) * s 0 * s 6 + (-90) * s 0 * s 7 + (50) * s 1 * s 1 + (-150) * s 1 * s 2 + (-150) * s 1 * s 3 + (-100) * s 1 * s 4 + (-90) * s 1 * s 5 + (-90) * s 1 * s 6 + (-90) * s 1 * s 7 + (50) * s 2 * s 2 + (-150) * s 2 * s 3 + (-100) * s 2 * s 4 + (-90) * s 2 * s 5 + (-90) * s 2 * s 6 + (-90) * s 2 * s 7 + (50) * s 3 * s 3 + (-100) * s 3 * s 4 + (-90) * s 3 * s 5 + (-90) * s 3 * s 6 + (-90) * s 3 * s 7 + (50) * s 4 * s 4 + (-60) * s 4 * s 5 + (-60) * s 4 * s 6 + (-60) * s 4 * s 7 + (48) * s 5 * s 5 + (-54) * s 5 * s 6 + (-54) * s 5 * s 7 + (48) * s 6 * s 6 + (-54) * s 6 * s 7 + (48) * s 7 * s 7

theorem editedQuad26_expansion (s : Fin 8 → ℤ) : groupedQuad editedCoeff26 s = editedPoly26 s := by
  simp only [groupedQuad, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (((50) * s 0 * s 0 + ((-75) * s 0 * s 1 + ((-75) * s 0 * s 2 + ((-75) * s 0 * s 3 + ((-50) * s 0 * s 4 + ((-45) * s 0 * s 5 + ((-45) * s 0 * s 6 + ((-45) * s 0 * s 7 + 0)))))))) + (((-75) * s 1 * s 0 + ((50) * s 1 * s 1 + ((-75) * s 1 * s 2 + ((-75) * s 1 * s 3 + ((-50) * s 1 * s 4 + ((-45) * s 1 * s 5 + ((-45) * s 1 * s 6 + ((-45) * s 1 * s 7 + 0)))))))) + (((-75) * s 2 * s 0 + ((-75) * s 2 * s 1 + ((50) * s 2 * s 2 + ((-75) * s 2 * s 3 + ((-50) * s 2 * s 4 + ((-45) * s 2 * s 5 + ((-45) * s 2 * s 6 + ((-45) * s 2 * s 7 + 0)))))))) + (((-75) * s 3 * s 0 + ((-75) * s 3 * s 1 + ((-75) * s 3 * s 2 + ((50) * s 3 * s 3 + ((-50) * s 3 * s 4 + ((-45) * s 3 * s 5 + ((-45) * s 3 * s 6 + ((-45) * s 3 * s 7 + 0)))))))) + (((-50) * s 4 * s 0 + ((-50) * s 4 * s 1 + ((-50) * s 4 * s 2 + ((-50) * s 4 * s 3 + ((50) * s 4 * s 4 + ((-30) * s 4 * s 5 + ((-30) * s 4 * s 6 + ((-30) * s 4 * s 7 + 0)))))))) + (((-45) * s 5 * s 0 + ((-45) * s 5 * s 1 + ((-45) * s 5 * s 2 + ((-45) * s 5 * s 3 + ((-30) * s 5 * s 4 + ((48) * s 5 * s 5 + ((-27) * s 5 * s 6 + ((-27) * s 5 * s 7 + 0)))))))) + (((-45) * s 6 * s 0 + ((-45) * s 6 * s 1 + ((-45) * s 6 * s 2 + ((-45) * s 6 * s 3 + ((-30) * s 6 * s 4 + ((-27) * s 6 * s 5 + ((48) * s 6 * s 6 + ((-27) * s 6 * s 7 + 0)))))))) + (((-45) * s 7 * s 0 + ((-45) * s 7 * s 1 + ((-45) * s 7 * s 2 + ((-45) * s 7 * s 3 + ((-30) * s 7 * s 4 + ((-27) * s 7 * s 5 + ((-27) * s 7 * s 6 + ((48) * s 7 * s 7 + 0)))))))) + 0)))))))) = editedPoly26 s
  unfold editedPoly26
  ring

def editedS26 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 2) (x4 : Fin 5) (x5 : Fin 6) (x6 : Fin 6) (x7 : Fin 6) : Fin 8 → ℤ := ![2*(x0.val : ℤ)-1, 2*(x1.val : ℤ)-1, 2*(x2.val : ℤ)-1, 2*(x3.val : ℤ)-1, 2*(x4.val : ℤ)-4, 2*(x5.val : ℤ)-5, 2*(x6.val : ℤ)-5, 2*(x7.val : ℤ)-5]
def editedProfile26 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 2) (x4 : Fin 5) (x5 : Fin 6) (x6 : Fin 6) (x7 : Fin 6) : Prop := editedPoly26 (editedS26 x0 x1 x2 x3 x4 x5 x6 x7) = 2250

set_option maxRecDepth 8192 in
set_option maxHeartbeats 60000000 in
theorem editedProfile26_modular (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) : ∀ (x3 : Fin 2) (x4 : Fin 5) (x5 : Fin 6) (x6 : Fin 6) (x7 : Fin 6),
    editedProfile26 x0 x1 x2 x3 x4 x5 x6 x7 → ((2) * ((editedS26 x0 x1 x2 x3 x4 x5 x6 x7) 0 * (editedS26 x0 x1 x2 x3 x4 x5 x6 x7) 3) + (1) * ((editedS26 x0 x1 x2 x3 x4 x5 x6 x7) 0 * (editedS26 x0 x1 x2 x3 x4 x5 x6 x7) 5) + (1) * ((editedS26 x0 x1 x2 x3 x4 x5 x6 x7) 0 * (editedS26 x0 x1 x2 x3 x4 x5 x6 x7) 6) + (1) * ((editedS26 x0 x1 x2 x3 x4 x5 x6 x7) 0 * (editedS26 x0 x1 x2 x3 x4 x5 x6 x7) 7) + (2) * ((editedS26 x0 x1 x2 x3 x4 x5 x6 x7) 1 * (editedS26 x0 x1 x2 x3 x4 x5 x6 x7) 2) + (1) * ((editedS26 x0 x1 x2 x3 x4 x5 x6 x7) 1 * (editedS26 x0 x1 x2 x3 x4 x5 x6 x7) 5) + (1) * ((editedS26 x0 x1 x2 x3 x4 x5 x6 x7) 1 * (editedS26 x0 x1 x2 x3 x4 x5 x6 x7) 6) + (1) * ((editedS26 x0 x1 x2 x3 x4 x5 x6 x7) 1 * (editedS26 x0 x1 x2 x3 x4 x5 x6 x7) 7) + (1) * ((editedS26 x0 x1 x2 x3 x4 x5 x6 x7) 2 * (editedS26 x0 x1 x2 x3 x4 x5 x6 x7) 5) + (1) * ((editedS26 x0 x1 x2 x3 x4 x5 x6 x7) 2 * (editedS26 x0 x1 x2 x3 x4 x5 x6 x7) 6) + (1) * ((editedS26 x0 x1 x2 x3 x4 x5 x6 x7) 2 * (editedS26 x0 x1 x2 x3 x4 x5 x6 x7) 7) + (1) * ((editedS26 x0 x1 x2 x3 x4 x5 x6 x7) 3 * (editedS26 x0 x1 x2 x3 x4 x5 x6 x7) 5) + (1) * ((editedS26 x0 x1 x2 x3 x4 x5 x6 x7) 3 * (editedS26 x0 x1 x2 x3 x4 x5 x6 x7) 6) + (1) * ((editedS26 x0 x1 x2 x3 x4 x5 x6 x7) 3 * (editedS26 x0 x1 x2 x3 x4 x5 x6 x7) 7) + (1) * ((editedS26 x0 x1 x2 x3 x4 x5 x6 x7) 5 * (editedS26 x0 x1 x2 x3 x4 x5 x6 x7) 5) + (1) * ((editedS26 x0 x1 x2 x3 x4 x5 x6 x7) 6 * (editedS26 x0 x1 x2 x3 x4 x5 x6 x7) 6) + (1) * ((editedS26 x0 x1 x2 x3 x4 x5 x6 x7) 7 * (editedS26 x0 x1 x2 x3 x4 x5 x6 x7) 7)) % 3 = 0 := by
  unfold editedProfile26
  fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem editedInverse26 : editedGram26 * groupedInverse editedLabel26 editedCoeff26 750 =
    (15000 : ℤ) • (1 : ZMatrix 23) := by
  have h : ∀ i j : Fin 23, (editedGram26 * groupedInverse editedLabel26 editedCoeff26 750) i j =
      ((15000 : ℤ) • (1 : ZMatrix 23)) i j := by
    intro i
    fin_cases i <;> decide +kernel
  ext i j
  exact h i j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem no_editedGram26 {A : ZMatrix 23} (hA : IsSign A) (hd : A.det ≠ 0)
    (hG : gram A = editedGram26) : False := by
  have h0 (j : Fin 23) := label_sum_domain (k := 1) editedLabel26 0 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h1 (j : Fin 23) := label_sum_domain (k := 1) editedLabel26 1 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h2 (j : Fin 23) := label_sum_domain (k := 1) editedLabel26 2 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h3 (j : Fin 23) := label_sum_domain (k := 1) editedLabel26 3 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h4 (j : Fin 23) := label_sum_domain (k := 4) editedLabel26 4 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h5 (j : Fin 23) := label_sum_domain (k := 5) editedLabel26 5 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h6 (j : Fin 23) := label_sum_domain (k := 5) editedLabel26 6 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h7 (j : Fin 23) := label_sum_domain (k := 5) editedLabel26 7 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  let x0 : Fin 23 → Fin 2 := fun j => Classical.choose (h0 j)
  let x1 : Fin 23 → Fin 2 := fun j => Classical.choose (h1 j)
  let x2 : Fin 23 → Fin 2 := fun j => Classical.choose (h2 j)
  let x3 : Fin 23 → Fin 2 := fun j => Classical.choose (h3 j)
  let x4 : Fin 23 → Fin 5 := fun j => Classical.choose (h4 j)
  let x5 : Fin 23 → Fin 6 := fun j => Classical.choose (h5 j)
  let x6 : Fin 23 → Fin 6 := fun j => Classical.choose (h6 j)
  let x7 : Fin 23 → Fin 6 := fun j => Classical.choose (h7 j)
  have hx0 (j : Fin 23) : labelSum editedLabel26 (fun i => A i j) 0 = 2*((x0 j).val : ℤ)-1 := Classical.choose_spec (h0 j)
  have hx1 (j : Fin 23) : labelSum editedLabel26 (fun i => A i j) 1 = 2*((x1 j).val : ℤ)-1 := Classical.choose_spec (h1 j)
  have hx2 (j : Fin 23) : labelSum editedLabel26 (fun i => A i j) 2 = 2*((x2 j).val : ℤ)-1 := Classical.choose_spec (h2 j)
  have hx3 (j : Fin 23) : labelSum editedLabel26 (fun i => A i j) 3 = 2*((x3 j).val : ℤ)-1 := Classical.choose_spec (h3 j)
  have hx4 (j : Fin 23) : labelSum editedLabel26 (fun i => A i j) 4 = 2*((x4 j).val : ℤ)-4 := Classical.choose_spec (h4 j)
  have hx5 (j : Fin 23) : labelSum editedLabel26 (fun i => A i j) 5 = 2*((x5 j).val : ℤ)-5 := Classical.choose_spec (h5 j)
  have hx6 (j : Fin 23) : labelSum editedLabel26 (fun i => A i j) 6 = 2*((x6 j).val : ℤ)-5 := Classical.choose_spec (h6 j)
  have hx7 (j : Fin 23) : labelSum editedLabel26 (fun i => A i j) 7 = 2*((x7 j).val : ℤ)-5 := Classical.choose_spec (h7 j)
  have hp (j : Fin 23) : editedProfile26 (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (x7 j) := by
    have he := grouped_profile_equation A editedLabel26 editedCoeff26 750 hA hd (by rw [hG]; exact editedInverse26) j
    rw [editedQuad26_expansion] at he
    unfold editedPoly26 at he
    rw [hx0 j, hx1 j, hx2 j, hx3 j, hx4 j, hx5 j, hx6 j, hx7 j] at he
    exact he
  have hm0 := label_sum_moment A editedLabel26 0 3
  rw [hG] at hm0
  have hv0 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel26 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel26 k = 3), editedGram26 i k) = (-1 : ℤ) := by decide +kernel
  rw [hv0] at hm0
  have hm1 := label_sum_moment A editedLabel26 0 5
  rw [hG] at hm1
  have hv1 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel26 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel26 k = 5), editedGram26 i k) = (-5 : ℤ) := by decide +kernel
  rw [hv1] at hm1
  have hm2 := label_sum_moment A editedLabel26 0 6
  rw [hG] at hm2
  have hv2 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel26 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel26 k = 6), editedGram26 i k) = (-5 : ℤ) := by decide +kernel
  rw [hv2] at hm2
  have hm3 := label_sum_moment A editedLabel26 0 7
  rw [hG] at hm3
  have hv3 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel26 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel26 k = 7), editedGram26 i k) = (-5 : ℤ) := by decide +kernel
  rw [hv3] at hm3
  have hm4 := label_sum_moment A editedLabel26 1 2
  rw [hG] at hm4
  have hv4 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel26 i = 1),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel26 k = 2), editedGram26 i k) = (-1 : ℤ) := by decide +kernel
  rw [hv4] at hm4
  have hm5 := label_sum_moment A editedLabel26 1 5
  rw [hG] at hm5
  have hv5 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel26 i = 1),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel26 k = 5), editedGram26 i k) = (-5 : ℤ) := by decide +kernel
  rw [hv5] at hm5
  have hm6 := label_sum_moment A editedLabel26 1 6
  rw [hG] at hm6
  have hv6 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel26 i = 1),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel26 k = 6), editedGram26 i k) = (-5 : ℤ) := by decide +kernel
  rw [hv6] at hm6
  have hm7 := label_sum_moment A editedLabel26 1 7
  rw [hG] at hm7
  have hv7 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel26 i = 1),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel26 k = 7), editedGram26 i k) = (-5 : ℤ) := by decide +kernel
  rw [hv7] at hm7
  have hm8 := label_sum_moment A editedLabel26 2 5
  rw [hG] at hm8
  have hv8 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel26 i = 2),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel26 k = 5), editedGram26 i k) = (-5 : ℤ) := by decide +kernel
  rw [hv8] at hm8
  have hm9 := label_sum_moment A editedLabel26 2 6
  rw [hG] at hm9
  have hv9 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel26 i = 2),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel26 k = 6), editedGram26 i k) = (-5 : ℤ) := by decide +kernel
  rw [hv9] at hm9
  have hm10 := label_sum_moment A editedLabel26 2 7
  rw [hG] at hm10
  have hv10 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel26 i = 2),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel26 k = 7), editedGram26 i k) = (-5 : ℤ) := by decide +kernel
  rw [hv10] at hm10
  have hm11 := label_sum_moment A editedLabel26 3 5
  rw [hG] at hm11
  have hv11 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel26 i = 3),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel26 k = 5), editedGram26 i k) = (-5 : ℤ) := by decide +kernel
  rw [hv11] at hm11
  have hm12 := label_sum_moment A editedLabel26 3 6
  rw [hG] at hm12
  have hv12 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel26 i = 3),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel26 k = 6), editedGram26 i k) = (-5 : ℤ) := by decide +kernel
  rw [hv12] at hm12
  have hm13 := label_sum_moment A editedLabel26 3 7
  rw [hG] at hm13
  have hv13 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel26 i = 3),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel26 k = 7), editedGram26 i k) = (-5 : ℤ) := by decide +kernel
  rw [hv13] at hm13
  have hm14 := label_sum_moment A editedLabel26 5 5
  rw [hG] at hm14
  have hv14 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel26 i = 5),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel26 k = 5), editedGram26 i k) = (175 : ℤ) := by decide +kernel
  rw [hv14] at hm14
  have hm15 := label_sum_moment A editedLabel26 6 6
  rw [hG] at hm15
  have hv15 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel26 i = 6),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel26 k = 6), editedGram26 i k) = (175 : ℤ) := by decide +kernel
  rw [hv15] at hm15
  have hm16 := label_sum_moment A editedLabel26 7 7
  rw [hG] at hm16
  have hv16 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel26 i = 7),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel26 k = 7), editedGram26 i k) = (175 : ℤ) := by decide +kernel
  rw [hv16] at hm16
  let f : Fin 23 → Fin 17 → ℤ := fun j => ![labelSum editedLabel26 (fun i => A i j) 0 * labelSum editedLabel26 (fun i => A i j) 3, labelSum editedLabel26 (fun i => A i j) 0 * labelSum editedLabel26 (fun i => A i j) 5, labelSum editedLabel26 (fun i => A i j) 0 * labelSum editedLabel26 (fun i => A i j) 6, labelSum editedLabel26 (fun i => A i j) 0 * labelSum editedLabel26 (fun i => A i j) 7, labelSum editedLabel26 (fun i => A i j) 1 * labelSum editedLabel26 (fun i => A i j) 2, labelSum editedLabel26 (fun i => A i j) 1 * labelSum editedLabel26 (fun i => A i j) 5, labelSum editedLabel26 (fun i => A i j) 1 * labelSum editedLabel26 (fun i => A i j) 6, labelSum editedLabel26 (fun i => A i j) 1 * labelSum editedLabel26 (fun i => A i j) 7, labelSum editedLabel26 (fun i => A i j) 2 * labelSum editedLabel26 (fun i => A i j) 5, labelSum editedLabel26 (fun i => A i j) 2 * labelSum editedLabel26 (fun i => A i j) 6, labelSum editedLabel26 (fun i => A i j) 2 * labelSum editedLabel26 (fun i => A i j) 7, labelSum editedLabel26 (fun i => A i j) 3 * labelSum editedLabel26 (fun i => A i j) 5, labelSum editedLabel26 (fun i => A i j) 3 * labelSum editedLabel26 (fun i => A i j) 6, labelSum editedLabel26 (fun i => A i j) 3 * labelSum editedLabel26 (fun i => A i j) 7, labelSum editedLabel26 (fun i => A i j) 5 * labelSum editedLabel26 (fun i => A i j) 5, labelSum editedLabel26 (fun i => A i j) 6 * labelSum editedLabel26 (fun i => A i j) 6, labelSum editedLabel26 (fun i => A i j) 7 * labelSum editedLabel26 (fun i => A i j) 7]
  have hm : ∀ i : Fin 17, (∑ j, f j i) = (![-1, -5, -5, -5, -1, -5, -5, -5, -5, -5, -5, -5, -5, -5, 175, 175, 175] : Fin 17 → ℤ) i := by
    intro i
    fin_cases i
    · exact hm0
    · exact hm1
    · exact hm2
    · exact hm3
    · exact hm4
    · exact hm5
    · exact hm6
    · exact hm7
    · exact hm8
    · exact hm9
    · exact hm10
    · exact hm11
    · exact hm12
    · exact hm13
    · exact hm14
    · exact hm15
    · exact hm16
  apply modular_moment_obstruction (![2, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] : Fin 17 → ℤ) (![-1, -5, -5, -5, -1, -5, -5, -5, -5, -5, -5, -5, -5, -5, 175, 175, 175] : Fin 17 → ℤ) f hm
  · intro j
    have h := editedProfile26_modular (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (x7 j) (hp j)
    have hs : (∑ i : Fin 17, (![2, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] : Fin 17 → ℤ) i * f j i) =
        (2) * (labelSum editedLabel26 (fun i => A i j) 0 * labelSum editedLabel26 (fun i => A i j) 3) + (1) * (labelSum editedLabel26 (fun i => A i j) 0 * labelSum editedLabel26 (fun i => A i j) 5) + (1) * (labelSum editedLabel26 (fun i => A i j) 0 * labelSum editedLabel26 (fun i => A i j) 6) + (1) * (labelSum editedLabel26 (fun i => A i j) 0 * labelSum editedLabel26 (fun i => A i j) 7) + (2) * (labelSum editedLabel26 (fun i => A i j) 1 * labelSum editedLabel26 (fun i => A i j) 2) + (1) * (labelSum editedLabel26 (fun i => A i j) 1 * labelSum editedLabel26 (fun i => A i j) 5) + (1) * (labelSum editedLabel26 (fun i => A i j) 1 * labelSum editedLabel26 (fun i => A i j) 6) + (1) * (labelSum editedLabel26 (fun i => A i j) 1 * labelSum editedLabel26 (fun i => A i j) 7) + (1) * (labelSum editedLabel26 (fun i => A i j) 2 * labelSum editedLabel26 (fun i => A i j) 5) + (1) * (labelSum editedLabel26 (fun i => A i j) 2 * labelSum editedLabel26 (fun i => A i j) 6) + (1) * (labelSum editedLabel26 (fun i => A i j) 2 * labelSum editedLabel26 (fun i => A i j) 7) + (1) * (labelSum editedLabel26 (fun i => A i j) 3 * labelSum editedLabel26 (fun i => A i j) 5) + (1) * (labelSum editedLabel26 (fun i => A i j) 3 * labelSum editedLabel26 (fun i => A i j) 6) + (1) * (labelSum editedLabel26 (fun i => A i j) 3 * labelSum editedLabel26 (fun i => A i j) 7) + (1) * (labelSum editedLabel26 (fun i => A i j) 5 * labelSum editedLabel26 (fun i => A i j) 5) + (1) * (labelSum editedLabel26 (fun i => A i j) 6 * labelSum editedLabel26 (fun i => A i j) 6) + (1) * (labelSum editedLabel26 (fun i => A i j) 7 * labelSum editedLabel26 (fun i => A i j) 7) := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
      change ((2) * (labelSum editedLabel26 (fun i => A i j) 0 * labelSum editedLabel26 (fun i => A i j) 3) + ((1) * (labelSum editedLabel26 (fun i => A i j) 0 * labelSum editedLabel26 (fun i => A i j) 5) + ((1) * (labelSum editedLabel26 (fun i => A i j) 0 * labelSum editedLabel26 (fun i => A i j) 6) + ((1) * (labelSum editedLabel26 (fun i => A i j) 0 * labelSum editedLabel26 (fun i => A i j) 7) + ((2) * (labelSum editedLabel26 (fun i => A i j) 1 * labelSum editedLabel26 (fun i => A i j) 2) + ((1) * (labelSum editedLabel26 (fun i => A i j) 1 * labelSum editedLabel26 (fun i => A i j) 5) + ((1) * (labelSum editedLabel26 (fun i => A i j) 1 * labelSum editedLabel26 (fun i => A i j) 6) + ((1) * (labelSum editedLabel26 (fun i => A i j) 1 * labelSum editedLabel26 (fun i => A i j) 7) + ((1) * (labelSum editedLabel26 (fun i => A i j) 2 * labelSum editedLabel26 (fun i => A i j) 5) + ((1) * (labelSum editedLabel26 (fun i => A i j) 2 * labelSum editedLabel26 (fun i => A i j) 6) + ((1) * (labelSum editedLabel26 (fun i => A i j) 2 * labelSum editedLabel26 (fun i => A i j) 7) + ((1) * (labelSum editedLabel26 (fun i => A i j) 3 * labelSum editedLabel26 (fun i => A i j) 5) + ((1) * (labelSum editedLabel26 (fun i => A i j) 3 * labelSum editedLabel26 (fun i => A i j) 6) + ((1) * (labelSum editedLabel26 (fun i => A i j) 3 * labelSum editedLabel26 (fun i => A i j) 7) + ((1) * (labelSum editedLabel26 (fun i => A i j) 5 * labelSum editedLabel26 (fun i => A i j) 5) + ((1) * (labelSum editedLabel26 (fun i => A i j) 6 * labelSum editedLabel26 (fun i => A i j) 6) + ((1) * (labelSum editedLabel26 (fun i => A i j) 7 * labelSum editedLabel26 (fun i => A i j) 7) + 0))))))))))))))))) = _
      ring
    rw [hs, hx0 j, hx1 j, hx2 j, hx3 j, hx5 j, hx6 j, hx7 j]
    exact h
  · norm_num [Fin.sum_univ_succ]

end Hadamard
