module

public import Hadamard.Bounds.GroupedInverse
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- R16 representative 22: [1, 2, 2, 2, 3, 4, 9], edited block pair [4, 5].
def editedLabel22 : Fin 23 → Fin 9 := ![2, 3, 3, 4, 4, 5, 5, 0, 6, 6, 1, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8]
def editedCoeff22 : ZMatrix 9 := !![8281, -87220, -31850, -27300, -27300, -27300, 25725, -12985, -13650; -87220, 7056, -29400, -25200, -25200, -25200, -12740, 24500, -12600; -31850, -29400, 27636, -30520, -30520, -30520, -25970, -23030, -15260; -27300, -25200, -30520, 28048, -26160, -26160, -22260, -19740, -13080; -27300, -25200, -30520, -26160, 28048, -26160, -22260, -19740, -13080; -27300, -25200, -30520, -26160, -26160, 28048, -22260, -19740, -13080; 25725, -12740, -25970, -22260, -22260, -22260, 28273, -17885, -11130; -12985, 24500, -23030, -19740, -19740, -19740, -17885, 27097, -9870; -13650, -12600, -15260, -13080, -13080, -13080, -11130, -9870, 20564]
def editedBlock22 : ZMatrix 9 := !![3, -5, -1, -1, -1, -1, 3, -1, -1; -5, 3, -1, -1, -1, -1, -1, 3, -1; -1, -1, 3, -1, -1, -1, -1, -1, -1; -1, -1, -1, 3, -1, -1, -1, -1, -1; -1, -1, -1, -1, 3, -1, -1, -1, -1; -1, -1, -1, -1, -1, 3, -1, -1, -1; 3, -1, -1, -1, -1, -1, 3, -1, -1; -1, 3, -1, -1, -1, -1, -1, 3, -1; -1, -1, -1, -1, -1, -1, -1, -1, 3]
def editedGram22 : ZMatrix 23 := Matrix.of fun i j =>
  if i = j then 23 else editedBlock22 (editedLabel22 i) (editedLabel22 j)

def editedPoly22 (s : Fin 9 → ℤ) : ℤ := (8281) * s 0 * s 0 + (-174440) * s 0 * s 1 + (-63700) * s 0 * s 2 + (-54600) * s 0 * s 3 + (-54600) * s 0 * s 4 + (-54600) * s 0 * s 5 + (51450) * s 0 * s 6 + (-25970) * s 0 * s 7 + (-27300) * s 0 * s 8 + (7056) * s 1 * s 1 + (-58800) * s 1 * s 2 + (-50400) * s 1 * s 3 + (-50400) * s 1 * s 4 + (-50400) * s 1 * s 5 + (-25480) * s 1 * s 6 + (49000) * s 1 * s 7 + (-25200) * s 1 * s 8 + (27636) * s 2 * s 2 + (-61040) * s 2 * s 3 + (-61040) * s 2 * s 4 + (-61040) * s 2 * s 5 + (-51940) * s 2 * s 6 + (-46060) * s 2 * s 7 + (-30520) * s 2 * s 8 + (28048) * s 3 * s 3 + (-52320) * s 3 * s 4 + (-52320) * s 3 * s 5 + (-44520) * s 3 * s 6 + (-39480) * s 3 * s 7 + (-26160) * s 3 * s 8 + (28048) * s 4 * s 4 + (-52320) * s 4 * s 5 + (-44520) * s 4 * s 6 + (-39480) * s 4 * s 7 + (-26160) * s 4 * s 8 + (28048) * s 5 * s 5 + (-44520) * s 5 * s 6 + (-39480) * s 5 * s 7 + (-26160) * s 5 * s 8 + (28273) * s 6 * s 6 + (-35770) * s 6 * s 7 + (-22260) * s 6 * s 8 + (27097) * s 7 * s 7 + (-19740) * s 7 * s 8 + (20564) * s 8 * s 8

theorem editedQuad22_expansion (s : Fin 9 → ℤ) : groupedQuad editedCoeff22 s = editedPoly22 s := by
  simp only [groupedQuad, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (((8281) * s 0 * s 0 + ((-87220) * s 0 * s 1 + ((-31850) * s 0 * s 2 + ((-27300) * s 0 * s 3 + ((-27300) * s 0 * s 4 + ((-27300) * s 0 * s 5 + ((25725) * s 0 * s 6 + ((-12985) * s 0 * s 7 + ((-13650) * s 0 * s 8 + 0))))))))) + (((-87220) * s 1 * s 0 + ((7056) * s 1 * s 1 + ((-29400) * s 1 * s 2 + ((-25200) * s 1 * s 3 + ((-25200) * s 1 * s 4 + ((-25200) * s 1 * s 5 + ((-12740) * s 1 * s 6 + ((24500) * s 1 * s 7 + ((-12600) * s 1 * s 8 + 0))))))))) + (((-31850) * s 2 * s 0 + ((-29400) * s 2 * s 1 + ((27636) * s 2 * s 2 + ((-30520) * s 2 * s 3 + ((-30520) * s 2 * s 4 + ((-30520) * s 2 * s 5 + ((-25970) * s 2 * s 6 + ((-23030) * s 2 * s 7 + ((-15260) * s 2 * s 8 + 0))))))))) + (((-27300) * s 3 * s 0 + ((-25200) * s 3 * s 1 + ((-30520) * s 3 * s 2 + ((28048) * s 3 * s 3 + ((-26160) * s 3 * s 4 + ((-26160) * s 3 * s 5 + ((-22260) * s 3 * s 6 + ((-19740) * s 3 * s 7 + ((-13080) * s 3 * s 8 + 0))))))))) + (((-27300) * s 4 * s 0 + ((-25200) * s 4 * s 1 + ((-30520) * s 4 * s 2 + ((-26160) * s 4 * s 3 + ((28048) * s 4 * s 4 + ((-26160) * s 4 * s 5 + ((-22260) * s 4 * s 6 + ((-19740) * s 4 * s 7 + ((-13080) * s 4 * s 8 + 0))))))))) + (((-27300) * s 5 * s 0 + ((-25200) * s 5 * s 1 + ((-30520) * s 5 * s 2 + ((-26160) * s 5 * s 3 + ((-26160) * s 5 * s 4 + ((28048) * s 5 * s 5 + ((-22260) * s 5 * s 6 + ((-19740) * s 5 * s 7 + ((-13080) * s 5 * s 8 + 0))))))))) + (((25725) * s 6 * s 0 + ((-12740) * s 6 * s 1 + ((-25970) * s 6 * s 2 + ((-22260) * s 6 * s 3 + ((-22260) * s 6 * s 4 + ((-22260) * s 6 * s 5 + ((28273) * s 6 * s 6 + ((-17885) * s 6 * s 7 + ((-11130) * s 6 * s 8 + 0))))))))) + (((-12985) * s 7 * s 0 + ((24500) * s 7 * s 1 + ((-23030) * s 7 * s 2 + ((-19740) * s 7 * s 3 + ((-19740) * s 7 * s 4 + ((-19740) * s 7 * s 5 + ((-17885) * s 7 * s 6 + ((27097) * s 7 * s 7 + ((-9870) * s 7 * s 8 + 0))))))))) + (((-13650) * s 8 * s 0 + ((-12600) * s 8 * s 1 + ((-15260) * s 8 * s 2 + ((-13080) * s 8 * s 3 + ((-13080) * s 8 * s 4 + ((-13080) * s 8 * s 5 + ((-11130) * s 8 * s 6 + ((-9870) * s 8 * s 7 + ((20564) * s 8 * s 8 + 0))))))))) + 0))))))))) = _
  unfold editedPoly22
  ring

def editedS22 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 3) (x4 : Fin 3) (x5 : Fin 3) (x6 : Fin 3) (x7 : Fin 4) (x8 : Fin 10) : Fin 9 → ℤ := ![2*(x0.val : ℤ)-1, 2*(x1.val : ℤ)-1, 2*(x2.val : ℤ)-1, 2*(x3.val : ℤ)-2, 2*(x4.val : ℤ)-2, 2*(x5.val : ℤ)-2, 2*(x6.val : ℤ)-2, 2*(x7.val : ℤ)-3, 2*(x8.val : ℤ)-9]
def editedProfile22 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 3) (x4 : Fin 3) (x5 : Fin 3) (x6 : Fin 3) (x7 : Fin 4) (x8 : Fin 10) : Prop := editedPoly22 (editedS22 x0 x1 x2 x3 x4 x5 x6 x7 x8) = 1138368

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem editedProfile22_modular (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 3) : ∀ (x4 : Fin 3) (x5 : Fin 3) (x6 : Fin 3) (x7 : Fin 4) (x8 : Fin 10),
    editedProfile22 x0 x1 x2 x3 x4 x5 x6 x7 x8 → ((2) * ((editedS22 x0 x1 x2 x3 x4 x5 x6 x7 x8) 0 * (editedS22 x0 x1 x2 x3 x4 x5 x6 x7 x8) 0) + (1) * ((editedS22 x0 x1 x2 x3 x4 x5 x6 x7 x8) 0 * (editedS22 x0 x1 x2 x3 x4 x5 x6 x7 x8) 6)) % 3 = 0 := by
  unfold editedProfile22
  fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;> fin_cases x3 <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem editedInverse22 : editedGram22 * groupedInverse editedLabel22 editedCoeff22 379456 =
    (7589120 : ℤ) • (1 : ZMatrix 23) := by
  have h : ∀ i j : Fin 23, (editedGram22 * groupedInverse editedLabel22 editedCoeff22 379456) i j =
      ((7589120 : ℤ) • (1 : ZMatrix 23)) i j := by
    intro i
    fin_cases i <;> decide +kernel
  ext i j
  exact h i j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem no_editedGram22 {A : ZMatrix 23} (hA : IsSign A) (hd : A.det ≠ 0)
    (hG : gram A = editedGram22) : False := by
  have h0 (j : Fin 23) := label_sum_domain (k := 1) editedLabel22 0 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h1 (j : Fin 23) := label_sum_domain (k := 1) editedLabel22 1 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h2 (j : Fin 23) := label_sum_domain (k := 1) editedLabel22 2 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h3 (j : Fin 23) := label_sum_domain (k := 2) editedLabel22 3 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h4 (j : Fin 23) := label_sum_domain (k := 2) editedLabel22 4 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h5 (j : Fin 23) := label_sum_domain (k := 2) editedLabel22 5 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h6 (j : Fin 23) := label_sum_domain (k := 2) editedLabel22 6 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h7 (j : Fin 23) := label_sum_domain (k := 3) editedLabel22 7 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h8 (j : Fin 23) := label_sum_domain (k := 9) editedLabel22 8 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  let x0 : Fin 23 → Fin 2 := fun j => Classical.choose (h0 j)
  let x1 : Fin 23 → Fin 2 := fun j => Classical.choose (h1 j)
  let x2 : Fin 23 → Fin 2 := fun j => Classical.choose (h2 j)
  let x3 : Fin 23 → Fin 3 := fun j => Classical.choose (h3 j)
  let x4 : Fin 23 → Fin 3 := fun j => Classical.choose (h4 j)
  let x5 : Fin 23 → Fin 3 := fun j => Classical.choose (h5 j)
  let x6 : Fin 23 → Fin 3 := fun j => Classical.choose (h6 j)
  let x7 : Fin 23 → Fin 4 := fun j => Classical.choose (h7 j)
  let x8 : Fin 23 → Fin 10 := fun j => Classical.choose (h8 j)
  have hx0 (j : Fin 23) : labelSum editedLabel22 (fun i => A i j) 0 = 2*((x0 j).val : ℤ)-1 := Classical.choose_spec (h0 j)
  have hx1 (j : Fin 23) : labelSum editedLabel22 (fun i => A i j) 1 = 2*((x1 j).val : ℤ)-1 := Classical.choose_spec (h1 j)
  have hx2 (j : Fin 23) : labelSum editedLabel22 (fun i => A i j) 2 = 2*((x2 j).val : ℤ)-1 := Classical.choose_spec (h2 j)
  have hx3 (j : Fin 23) : labelSum editedLabel22 (fun i => A i j) 3 = 2*((x3 j).val : ℤ)-2 := Classical.choose_spec (h3 j)
  have hx4 (j : Fin 23) : labelSum editedLabel22 (fun i => A i j) 4 = 2*((x4 j).val : ℤ)-2 := Classical.choose_spec (h4 j)
  have hx5 (j : Fin 23) : labelSum editedLabel22 (fun i => A i j) 5 = 2*((x5 j).val : ℤ)-2 := Classical.choose_spec (h5 j)
  have hx6 (j : Fin 23) : labelSum editedLabel22 (fun i => A i j) 6 = 2*((x6 j).val : ℤ)-2 := Classical.choose_spec (h6 j)
  have hx7 (j : Fin 23) : labelSum editedLabel22 (fun i => A i j) 7 = 2*((x7 j).val : ℤ)-3 := Classical.choose_spec (h7 j)
  have hx8 (j : Fin 23) : labelSum editedLabel22 (fun i => A i j) 8 = 2*((x8 j).val : ℤ)-9 := Classical.choose_spec (h8 j)
  have hp (j : Fin 23) : editedProfile22 (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (x7 j) (x8 j) := by
    have he := grouped_profile_equation A editedLabel22 editedCoeff22 379456 hA hd (by rw [hG]; exact editedInverse22) j
    rw [editedQuad22_expansion] at he
    unfold editedPoly22 at he
    rw [hx0 j, hx1 j, hx2 j, hx3 j, hx4 j, hx5 j, hx6 j, hx7 j, hx8 j] at he
    exact he
  have hm0 := label_sum_moment A editedLabel22 0 0
  rw [hG] at hm0
  have hv0 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel22 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel22 k = 0), editedGram22 i k) = (23 : ℤ) := by decide +kernel
  rw [hv0] at hm0
  have hm1 := label_sum_moment A editedLabel22 0 6
  rw [hG] at hm1
  have hv1 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel22 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel22 k = 6), editedGram22 i k) = (6 : ℤ) := by decide +kernel
  rw [hv1] at hm1
  let f : Fin 23 → Fin 2 → ℤ := fun j => ![labelSum editedLabel22 (fun i => A i j) 0 * labelSum editedLabel22 (fun i => A i j) 0, labelSum editedLabel22 (fun i => A i j) 0 * labelSum editedLabel22 (fun i => A i j) 6]
  have hm : ∀ i : Fin 2, (∑ j, f j i) = (![23, 6] : Fin 2 → ℤ) i := by
    intro i
    fin_cases i
    · exact hm0
    · exact hm1
  apply modular_moment_obstruction (![2, 1] : Fin 2 → ℤ) (![23, 6] : Fin 2 → ℤ) f hm
  · intro j
    have h := editedProfile22_modular (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (x7 j) (x8 j) (hp j)
    have hs : (∑ i : Fin 2, (![2, 1] : Fin 2 → ℤ) i * f j i) =
        (2) * (labelSum editedLabel22 (fun i => A i j) 0 * labelSum editedLabel22 (fun i => A i j) 0) + (1) * (labelSum editedLabel22 (fun i => A i j) 0 * labelSum editedLabel22 (fun i => A i j) 6) := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
      change ((2) * (labelSum editedLabel22 (fun i => A i j) 0 * labelSum editedLabel22 (fun i => A i j) 0) + ((1) * (labelSum editedLabel22 (fun i => A i j) 0 * labelSum editedLabel22 (fun i => A i j) 6) + 0)) = _
      ring
    rw [hs, hx0 j, hx6 j]
    exact h
  · norm_num [Fin.sum_univ_succ]

end Hadamard
