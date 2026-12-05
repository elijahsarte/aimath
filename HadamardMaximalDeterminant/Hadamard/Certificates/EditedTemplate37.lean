module

public import Hadamard.Bounds.GroupedInverse
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- R16 representative 37: [1, 1, 1, 1, 1, 1, 5, 5, 7], edited block pair [0, 1].
def editedLabel37 : Fin 23 → Fin 9 := ![0, 1, 2, 3, 4, 5, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8]
def editedCoeff37 : ZMatrix 9 := !![45, 1125, -300, -300, -300, -300, -180, -180, -150; 1125, 45, -300, -300, -300, -300, -180, -180, -150; -300, -300, 320, -400, -400, -400, -240, -240, -200; -300, -300, -400, 320, -400, -400, -240, -240, -200; -300, -300, -400, -400, 320, -400, -240, -240, -200; -300, -300, -400, -400, -400, 320, -240, -240, -200; -180, -180, -240, -240, -240, -240, 288, -144, -120; -180, -180, -240, -240, -240, -240, -144, 288, -120; -150, -150, -200, -200, -200, -200, -120, -120, 260]
def editedBlock37 : ZMatrix 9 := !![3, 7, -1, -1, -1, -1, -1, -1, -1; 7, 3, -1, -1, -1, -1, -1, -1, -1; -1, -1, 3, -1, -1, -1, -1, -1, -1; -1, -1, -1, 3, -1, -1, -1, -1, -1; -1, -1, -1, -1, 3, -1, -1, -1, -1; -1, -1, -1, -1, -1, 3, -1, -1, -1; -1, -1, -1, -1, -1, -1, 3, -1, -1; -1, -1, -1, -1, -1, -1, -1, 3, -1; -1, -1, -1, -1, -1, -1, -1, -1, 3]
def editedGram37 : ZMatrix 23 := Matrix.of fun i j =>
  if i = j then 23 else editedBlock37 (editedLabel37 i) (editedLabel37 j)

def editedPoly37 (s : Fin 9 → ℤ) : ℤ := (45) * s 0 * s 0 + (2250) * s 0 * s 1 + (-600) * s 0 * s 2 + (-600) * s 0 * s 3 + (-600) * s 0 * s 4 + (-600) * s 0 * s 5 + (-360) * s 0 * s 6 + (-360) * s 0 * s 7 + (-300) * s 0 * s 8 + (45) * s 1 * s 1 + (-600) * s 1 * s 2 + (-600) * s 1 * s 3 + (-600) * s 1 * s 4 + (-600) * s 1 * s 5 + (-360) * s 1 * s 6 + (-360) * s 1 * s 7 + (-300) * s 1 * s 8 + (320) * s 2 * s 2 + (-800) * s 2 * s 3 + (-800) * s 2 * s 4 + (-800) * s 2 * s 5 + (-480) * s 2 * s 6 + (-480) * s 2 * s 7 + (-400) * s 2 * s 8 + (320) * s 3 * s 3 + (-800) * s 3 * s 4 + (-800) * s 3 * s 5 + (-480) * s 3 * s 6 + (-480) * s 3 * s 7 + (-400) * s 3 * s 8 + (320) * s 4 * s 4 + (-800) * s 4 * s 5 + (-480) * s 4 * s 6 + (-480) * s 4 * s 7 + (-400) * s 4 * s 8 + (320) * s 5 * s 5 + (-480) * s 5 * s 6 + (-480) * s 5 * s 7 + (-400) * s 5 * s 8 + (288) * s 6 * s 6 + (-288) * s 6 * s 7 + (-240) * s 6 * s 8 + (288) * s 7 * s 7 + (-240) * s 7 * s 8 + (260) * s 8 * s 8

theorem editedQuad37_expansion (s : Fin 9 → ℤ) : groupedQuad editedCoeff37 s = editedPoly37 s := by
  simp only [groupedQuad, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (((45) * s 0 * s 0 + ((1125) * s 0 * s 1 + ((-300) * s 0 * s 2 + ((-300) * s 0 * s 3 + ((-300) * s 0 * s 4 + ((-300) * s 0 * s 5 + ((-180) * s 0 * s 6 + ((-180) * s 0 * s 7 + ((-150) * s 0 * s 8 + 0))))))))) + (((1125) * s 1 * s 0 + ((45) * s 1 * s 1 + ((-300) * s 1 * s 2 + ((-300) * s 1 * s 3 + ((-300) * s 1 * s 4 + ((-300) * s 1 * s 5 + ((-180) * s 1 * s 6 + ((-180) * s 1 * s 7 + ((-150) * s 1 * s 8 + 0))))))))) + (((-300) * s 2 * s 0 + ((-300) * s 2 * s 1 + ((320) * s 2 * s 2 + ((-400) * s 2 * s 3 + ((-400) * s 2 * s 4 + ((-400) * s 2 * s 5 + ((-240) * s 2 * s 6 + ((-240) * s 2 * s 7 + ((-200) * s 2 * s 8 + 0))))))))) + (((-300) * s 3 * s 0 + ((-300) * s 3 * s 1 + ((-400) * s 3 * s 2 + ((320) * s 3 * s 3 + ((-400) * s 3 * s 4 + ((-400) * s 3 * s 5 + ((-240) * s 3 * s 6 + ((-240) * s 3 * s 7 + ((-200) * s 3 * s 8 + 0))))))))) + (((-300) * s 4 * s 0 + ((-300) * s 4 * s 1 + ((-400) * s 4 * s 2 + ((-400) * s 4 * s 3 + ((320) * s 4 * s 4 + ((-400) * s 4 * s 5 + ((-240) * s 4 * s 6 + ((-240) * s 4 * s 7 + ((-200) * s 4 * s 8 + 0))))))))) + (((-300) * s 5 * s 0 + ((-300) * s 5 * s 1 + ((-400) * s 5 * s 2 + ((-400) * s 5 * s 3 + ((-400) * s 5 * s 4 + ((320) * s 5 * s 5 + ((-240) * s 5 * s 6 + ((-240) * s 5 * s 7 + ((-200) * s 5 * s 8 + 0))))))))) + (((-180) * s 6 * s 0 + ((-180) * s 6 * s 1 + ((-240) * s 6 * s 2 + ((-240) * s 6 * s 3 + ((-240) * s 6 * s 4 + ((-240) * s 6 * s 5 + ((288) * s 6 * s 6 + ((-144) * s 6 * s 7 + ((-120) * s 6 * s 8 + 0))))))))) + (((-180) * s 7 * s 0 + ((-180) * s 7 * s 1 + ((-240) * s 7 * s 2 + ((-240) * s 7 * s 3 + ((-240) * s 7 * s 4 + ((-240) * s 7 * s 5 + ((-144) * s 7 * s 6 + ((288) * s 7 * s 7 + ((-120) * s 7 * s 8 + 0))))))))) + (((-150) * s 8 * s 0 + ((-150) * s 8 * s 1 + ((-200) * s 8 * s 2 + ((-200) * s 8 * s 3 + ((-200) * s 8 * s 4 + ((-200) * s 8 * s 5 + ((-120) * s 8 * s 6 + ((-120) * s 8 * s 7 + ((260) * s 8 * s 8 + 0))))))))) + 0))))))))) = editedPoly37 s
  unfold editedPoly37
  ring

def editedS37 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 2) (x4 : Fin 2) (x5 : Fin 2) (x6 : Fin 6) (x7 : Fin 6) (x8 : Fin 8) : Fin 9 → ℤ := ![2*(x0.val : ℤ)-1, 2*(x1.val : ℤ)-1, 2*(x2.val : ℤ)-1, 2*(x3.val : ℤ)-1, 2*(x4.val : ℤ)-1, 2*(x5.val : ℤ)-1, 2*(x6.val : ℤ)-5, 2*(x7.val : ℤ)-5, 2*(x8.val : ℤ)-7]
def editedProfile37 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 2) (x4 : Fin 2) (x5 : Fin 2) (x6 : Fin 6) (x7 : Fin 6) (x8 : Fin 8) : Prop := editedPoly37 (editedS37 x0 x1 x2 x3 x4 x5 x6 x7 x8) = 12960

set_option maxRecDepth 8192 in
set_option maxHeartbeats 60000000 in
theorem editedProfile37_modular (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) : ∀ (x3 : Fin 2) (x4 : Fin 2) (x5 : Fin 2) (x6 : Fin 6) (x7 : Fin 6) (x8 : Fin 8),
    editedProfile37 x0 x1 x2 x3 x4 x5 x6 x7 x8 → ((2) * ((editedS37 x0 x1 x2 x3 x4 x5 x6 x7 x8) 0 * (editedS37 x0 x1 x2 x3 x4 x5 x6 x7 x8) 0) + (1) * ((editedS37 x0 x1 x2 x3 x4 x5 x6 x7 x8) 0 * (editedS37 x0 x1 x2 x3 x4 x5 x6 x7 x8) 1)) % 3 = 0 := by
  unfold editedProfile37
  fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem editedInverse37 : editedGram37 * groupedInverse editedLabel37 editedCoeff37 4320 =
    (86400 : ℤ) • (1 : ZMatrix 23) := by
  have h : ∀ i j : Fin 23, (editedGram37 * groupedInverse editedLabel37 editedCoeff37 4320) i j =
      ((86400 : ℤ) • (1 : ZMatrix 23)) i j := by
    intro i
    fin_cases i <;> decide +kernel
  ext i j
  exact h i j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem no_editedGram37 {A : ZMatrix 23} (hA : IsSign A) (hd : A.det ≠ 0)
    (hG : gram A = editedGram37) : False := by
  have h0 (j : Fin 23) := label_sum_domain (k := 1) editedLabel37 0 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h1 (j : Fin 23) := label_sum_domain (k := 1) editedLabel37 1 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h2 (j : Fin 23) := label_sum_domain (k := 1) editedLabel37 2 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h3 (j : Fin 23) := label_sum_domain (k := 1) editedLabel37 3 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h4 (j : Fin 23) := label_sum_domain (k := 1) editedLabel37 4 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h5 (j : Fin 23) := label_sum_domain (k := 1) editedLabel37 5 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h6 (j : Fin 23) := label_sum_domain (k := 5) editedLabel37 6 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h7 (j : Fin 23) := label_sum_domain (k := 5) editedLabel37 7 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h8 (j : Fin 23) := label_sum_domain (k := 7) editedLabel37 8 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  let x0 : Fin 23 → Fin 2 := fun j => Classical.choose (h0 j)
  let x1 : Fin 23 → Fin 2 := fun j => Classical.choose (h1 j)
  let x2 : Fin 23 → Fin 2 := fun j => Classical.choose (h2 j)
  let x3 : Fin 23 → Fin 2 := fun j => Classical.choose (h3 j)
  let x4 : Fin 23 → Fin 2 := fun j => Classical.choose (h4 j)
  let x5 : Fin 23 → Fin 2 := fun j => Classical.choose (h5 j)
  let x6 : Fin 23 → Fin 6 := fun j => Classical.choose (h6 j)
  let x7 : Fin 23 → Fin 6 := fun j => Classical.choose (h7 j)
  let x8 : Fin 23 → Fin 8 := fun j => Classical.choose (h8 j)
  have hx0 (j : Fin 23) : labelSum editedLabel37 (fun i => A i j) 0 = 2*((x0 j).val : ℤ)-1 := Classical.choose_spec (h0 j)
  have hx1 (j : Fin 23) : labelSum editedLabel37 (fun i => A i j) 1 = 2*((x1 j).val : ℤ)-1 := Classical.choose_spec (h1 j)
  have hx2 (j : Fin 23) : labelSum editedLabel37 (fun i => A i j) 2 = 2*((x2 j).val : ℤ)-1 := Classical.choose_spec (h2 j)
  have hx3 (j : Fin 23) : labelSum editedLabel37 (fun i => A i j) 3 = 2*((x3 j).val : ℤ)-1 := Classical.choose_spec (h3 j)
  have hx4 (j : Fin 23) : labelSum editedLabel37 (fun i => A i j) 4 = 2*((x4 j).val : ℤ)-1 := Classical.choose_spec (h4 j)
  have hx5 (j : Fin 23) : labelSum editedLabel37 (fun i => A i j) 5 = 2*((x5 j).val : ℤ)-1 := Classical.choose_spec (h5 j)
  have hx6 (j : Fin 23) : labelSum editedLabel37 (fun i => A i j) 6 = 2*((x6 j).val : ℤ)-5 := Classical.choose_spec (h6 j)
  have hx7 (j : Fin 23) : labelSum editedLabel37 (fun i => A i j) 7 = 2*((x7 j).val : ℤ)-5 := Classical.choose_spec (h7 j)
  have hx8 (j : Fin 23) : labelSum editedLabel37 (fun i => A i j) 8 = 2*((x8 j).val : ℤ)-7 := Classical.choose_spec (h8 j)
  have hp (j : Fin 23) : editedProfile37 (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (x7 j) (x8 j) := by
    have he := grouped_profile_equation A editedLabel37 editedCoeff37 4320 hA hd (by rw [hG]; exact editedInverse37) j
    rw [editedQuad37_expansion] at he
    unfold editedPoly37 at he
    rw [hx0 j, hx1 j, hx2 j, hx3 j, hx4 j, hx5 j, hx6 j, hx7 j, hx8 j] at he
    exact he
  have hm0 := label_sum_moment A editedLabel37 0 0
  rw [hG] at hm0
  have hv0 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel37 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel37 k = 0), editedGram37 i k) = (23 : ℤ) := by decide +kernel
  rw [hv0] at hm0
  have hm1 := label_sum_moment A editedLabel37 0 1
  rw [hG] at hm1
  have hv1 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel37 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel37 k = 1), editedGram37 i k) = (7 : ℤ) := by decide +kernel
  rw [hv1] at hm1
  let f : Fin 23 → Fin 2 → ℤ := fun j => ![labelSum editedLabel37 (fun i => A i j) 0 * labelSum editedLabel37 (fun i => A i j) 0, labelSum editedLabel37 (fun i => A i j) 0 * labelSum editedLabel37 (fun i => A i j) 1]
  have hm : ∀ i : Fin 2, (∑ j, f j i) = (![23, 7] : Fin 2 → ℤ) i := by
    intro i
    fin_cases i
    · exact hm0
    · exact hm1
  apply modular_moment_obstruction (![2, 1] : Fin 2 → ℤ) (![23, 7] : Fin 2 → ℤ) f hm
  · intro j
    have h := editedProfile37_modular (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (x7 j) (x8 j) (hp j)
    have hs : (∑ i : Fin 2, (![2, 1] : Fin 2 → ℤ) i * f j i) =
        (2) * (labelSum editedLabel37 (fun i => A i j) 0 * labelSum editedLabel37 (fun i => A i j) 0) + (1) * (labelSum editedLabel37 (fun i => A i j) 0 * labelSum editedLabel37 (fun i => A i j) 1) := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
      change ((2) * (labelSum editedLabel37 (fun i => A i j) 0 * labelSum editedLabel37 (fun i => A i j) 0) + ((1) * (labelSum editedLabel37 (fun i => A i j) 0 * labelSum editedLabel37 (fun i => A i j) 1) + 0)) = _
      ring
    rw [hs, hx0 j, hx1 j]
    exact h
  · norm_num [Fin.sum_univ_succ]

end Hadamard
