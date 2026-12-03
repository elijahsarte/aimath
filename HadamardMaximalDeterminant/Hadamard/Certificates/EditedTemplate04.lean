module

public import Hadamard.Bounds.GroupedInverse
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- R16 representative 4: [1, 2, 3, 3, 3, 11], edited block pair [1, 1].
def editedLabel04 : Fin 23 → Fin 7 := ![2, 0, 1, 3, 3, 3, 4, 4, 4, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6]
def editedCoeff04 : ZMatrix 7 := !![164, -160, -160, -120, -120, -120, -60; -160, 164, -160, -120, -120, -120, -60; -160, -160, 164, -120, -120, -120, -60; -120, -120, -120, 153, -90, -90, -45; -120, -120, -120, -90, 153, -90, -45; -120, -120, -120, -90, -90, 153, -45; -60, -60, -60, -45, -45, -45, 99]
def editedBlock04 : ZMatrix 7 := !![3, -1, -1, -1, -1, -1, -1; -1, 3, -1, -1, -1, -1, -1; -1, -1, 3, -1, -1, -1, -1; -1, -1, -1, 3, -1, -1, -1; -1, -1, -1, -1, 3, -1, -1; -1, -1, -1, -1, -1, 3, -1; -1, -1, -1, -1, -1, -1, 3]
def editedGram04 : ZMatrix 23 := Matrix.of fun i j =>
  if i = j then 23 else editedBlock04 (editedLabel04 i) (editedLabel04 j)

def editedPoly04 (s : Fin 7 → ℤ) : ℤ := (164) * s 0 * s 0 + (-320) * s 0 * s 1 + (-320) * s 0 * s 2 + (-240) * s 0 * s 3 + (-240) * s 0 * s 4 + (-240) * s 0 * s 5 + (-120) * s 0 * s 6 + (164) * s 1 * s 1 + (-320) * s 1 * s 2 + (-240) * s 1 * s 3 + (-240) * s 1 * s 4 + (-240) * s 1 * s 5 + (-120) * s 1 * s 6 + (164) * s 2 * s 2 + (-240) * s 2 * s 3 + (-240) * s 2 * s 4 + (-240) * s 2 * s 5 + (-120) * s 2 * s 6 + (153) * s 3 * s 3 + (-180) * s 3 * s 4 + (-180) * s 3 * s 5 + (-90) * s 3 * s 6 + (153) * s 4 * s 4 + (-180) * s 4 * s 5 + (-90) * s 4 * s 6 + (153) * s 5 * s 5 + (-90) * s 5 * s 6 + (99) * s 6 * s 6

theorem editedQuad04_expansion (s : Fin 7 → ℤ) : groupedQuad editedCoeff04 s = editedPoly04 s := by
  simp only [groupedQuad, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (((164) * s 0 * s 0 + ((-160) * s 0 * s 1 + ((-160) * s 0 * s 2 + ((-120) * s 0 * s 3 + ((-120) * s 0 * s 4 + ((-120) * s 0 * s 5 + ((-60) * s 0 * s 6 + 0))))))) + (((-160) * s 1 * s 0 + ((164) * s 1 * s 1 + ((-160) * s 1 * s 2 + ((-120) * s 1 * s 3 + ((-120) * s 1 * s 4 + ((-120) * s 1 * s 5 + ((-60) * s 1 * s 6 + 0))))))) + (((-160) * s 2 * s 0 + ((-160) * s 2 * s 1 + ((164) * s 2 * s 2 + ((-120) * s 2 * s 3 + ((-120) * s 2 * s 4 + ((-120) * s 2 * s 5 + ((-60) * s 2 * s 6 + 0))))))) + (((-120) * s 3 * s 0 + ((-120) * s 3 * s 1 + ((-120) * s 3 * s 2 + ((153) * s 3 * s 3 + ((-90) * s 3 * s 4 + ((-90) * s 3 * s 5 + ((-45) * s 3 * s 6 + 0))))))) + (((-120) * s 4 * s 0 + ((-120) * s 4 * s 1 + ((-120) * s 4 * s 2 + ((-90) * s 4 * s 3 + ((153) * s 4 * s 4 + ((-90) * s 4 * s 5 + ((-45) * s 4 * s 6 + 0))))))) + (((-120) * s 5 * s 0 + ((-120) * s 5 * s 1 + ((-120) * s 5 * s 2 + ((-90) * s 5 * s 3 + ((-90) * s 5 * s 4 + ((153) * s 5 * s 5 + ((-45) * s 5 * s 6 + 0))))))) + (((-60) * s 6 * s 0 + ((-60) * s 6 * s 1 + ((-60) * s 6 * s 2 + ((-45) * s 6 * s 3 + ((-45) * s 6 * s 4 + ((-45) * s 6 * s 5 + ((99) * s 6 * s 6 + 0))))))) + 0))))))) = editedPoly04 s
  unfold editedPoly04
  ring

def editedS04 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 4) (x4 : Fin 4) (x5 : Fin 4) (x6 : Fin 12) : Fin 7 → ℤ := ![2*(x0.val : ℤ)-1, 2*(x1.val : ℤ)-1, 2*(x2.val : ℤ)-1, 2*(x3.val : ℤ)-3, 2*(x4.val : ℤ)-3, 2*(x5.val : ℤ)-3, 2*(x6.val : ℤ)-11]
def editedProfile04 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 4) (x4 : Fin 4) (x5 : Fin 4) (x6 : Fin 12) : Prop := editedPoly04 (editedS04 x0 x1 x2 x3 x4 x5 x6) = 5832

set_option maxRecDepth 8192 in
set_option maxHeartbeats 60000000 in
theorem editedProfile04_modular (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) : ∀ (x3 : Fin 4) (x4 : Fin 4) (x5 : Fin 4) (x6 : Fin 12),
    editedProfile04 x0 x1 x2 x3 x4 x5 x6 → ((2) * ((editedS04 x0 x1 x2 x3 x4 x5 x6) 0 * (editedS04 x0 x1 x2 x3 x4 x5 x6) 0) + (1) * ((editedS04 x0 x1 x2 x3 x4 x5 x6) 0 * (editedS04 x0 x1 x2 x3 x4 x5 x6) 6)) % 3 = 0 := by
  unfold editedProfile04
  fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem editedInverse04 : editedGram04 * groupedInverse editedLabel04 editedCoeff04 1944 =
    (38880 : ℤ) • (1 : ZMatrix 23) := by
  have h : ∀ i j : Fin 23, (editedGram04 * groupedInverse editedLabel04 editedCoeff04 1944) i j =
      ((38880 : ℤ) • (1 : ZMatrix 23)) i j := by
    intro i
    fin_cases i <;> decide +kernel
  ext i j
  exact h i j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem no_editedGram04 {A : ZMatrix 23} (hA : IsSign A) (hd : A.det ≠ 0)
    (hG : gram A = editedGram04) : False := by
  have h0 (j : Fin 23) := label_sum_domain (k := 1) editedLabel04 0 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h1 (j : Fin 23) := label_sum_domain (k := 1) editedLabel04 1 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h2 (j : Fin 23) := label_sum_domain (k := 1) editedLabel04 2 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h3 (j : Fin 23) := label_sum_domain (k := 3) editedLabel04 3 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h4 (j : Fin 23) := label_sum_domain (k := 3) editedLabel04 4 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h5 (j : Fin 23) := label_sum_domain (k := 3) editedLabel04 5 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h6 (j : Fin 23) := label_sum_domain (k := 11) editedLabel04 6 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  let x0 : Fin 23 → Fin 2 := fun j => Classical.choose (h0 j)
  let x1 : Fin 23 → Fin 2 := fun j => Classical.choose (h1 j)
  let x2 : Fin 23 → Fin 2 := fun j => Classical.choose (h2 j)
  let x3 : Fin 23 → Fin 4 := fun j => Classical.choose (h3 j)
  let x4 : Fin 23 → Fin 4 := fun j => Classical.choose (h4 j)
  let x5 : Fin 23 → Fin 4 := fun j => Classical.choose (h5 j)
  let x6 : Fin 23 → Fin 12 := fun j => Classical.choose (h6 j)
  have hx0 (j : Fin 23) : labelSum editedLabel04 (fun i => A i j) 0 = 2*((x0 j).val : ℤ)-1 := Classical.choose_spec (h0 j)
  have hx1 (j : Fin 23) : labelSum editedLabel04 (fun i => A i j) 1 = 2*((x1 j).val : ℤ)-1 := Classical.choose_spec (h1 j)
  have hx2 (j : Fin 23) : labelSum editedLabel04 (fun i => A i j) 2 = 2*((x2 j).val : ℤ)-1 := Classical.choose_spec (h2 j)
  have hx3 (j : Fin 23) : labelSum editedLabel04 (fun i => A i j) 3 = 2*((x3 j).val : ℤ)-3 := Classical.choose_spec (h3 j)
  have hx4 (j : Fin 23) : labelSum editedLabel04 (fun i => A i j) 4 = 2*((x4 j).val : ℤ)-3 := Classical.choose_spec (h4 j)
  have hx5 (j : Fin 23) : labelSum editedLabel04 (fun i => A i j) 5 = 2*((x5 j).val : ℤ)-3 := Classical.choose_spec (h5 j)
  have hx6 (j : Fin 23) : labelSum editedLabel04 (fun i => A i j) 6 = 2*((x6 j).val : ℤ)-11 := Classical.choose_spec (h6 j)
  have hp (j : Fin 23) : editedProfile04 (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) := by
    have he := grouped_profile_equation A editedLabel04 editedCoeff04 1944 hA hd (by rw [hG]; exact editedInverse04) j
    rw [editedQuad04_expansion] at he
    unfold editedPoly04 at he
    rw [hx0 j, hx1 j, hx2 j, hx3 j, hx4 j, hx5 j, hx6 j] at he
    exact he
  have hm0 := label_sum_moment A editedLabel04 0 0
  rw [hG] at hm0
  have hv0 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel04 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel04 k = 0), editedGram04 i k) = (23 : ℤ) := by decide +kernel
  rw [hv0] at hm0
  have hm1 := label_sum_moment A editedLabel04 0 6
  rw [hG] at hm1
  have hv1 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel04 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel04 k = 6), editedGram04 i k) = (-11 : ℤ) := by decide +kernel
  rw [hv1] at hm1
  let f : Fin 23 → Fin 2 → ℤ := fun j => ![labelSum editedLabel04 (fun i => A i j) 0 * labelSum editedLabel04 (fun i => A i j) 0, labelSum editedLabel04 (fun i => A i j) 0 * labelSum editedLabel04 (fun i => A i j) 6]
  have hm : ∀ i : Fin 2, (∑ j, f j i) = (![23, -11] : Fin 2 → ℤ) i := by
    intro i
    fin_cases i
    · exact hm0
    · exact hm1
  apply modular_moment_obstruction (![2, 1] : Fin 2 → ℤ) (![23, -11] : Fin 2 → ℤ) f hm
  · intro j
    have h := editedProfile04_modular (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (hp j)
    have hs : (∑ i : Fin 2, (![2, 1] : Fin 2 → ℤ) i * f j i) =
        (2) * (labelSum editedLabel04 (fun i => A i j) 0 * labelSum editedLabel04 (fun i => A i j) 0) + (1) * (labelSum editedLabel04 (fun i => A i j) 0 * labelSum editedLabel04 (fun i => A i j) 6) := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
      change ((2) * (labelSum editedLabel04 (fun i => A i j) 0 * labelSum editedLabel04 (fun i => A i j) 0) + ((1) * (labelSum editedLabel04 (fun i => A i j) 0 * labelSum editedLabel04 (fun i => A i j) 6) + 0)) = _
      ring
    rw [hs, hx0 j, hx6 j]
    exact h
  · norm_num [Fin.sum_univ_succ]

end Hadamard
