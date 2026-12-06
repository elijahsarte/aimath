module

public import Hadamard.Bounds.GroupedInverse
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- R16 representative 41: [1, 1, 1, 2, 3, 3, 5, 7], edited block pair [0, 3].
def editedLabel41 : Fin 23 → Fin 9 := ![0, 2, 3, 1, 4, 5, 5, 5, 6, 6, 6, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8]
def editedCoeff41 : ZMatrix 9 := !![-400, 36000, -10000, -10000, -16000, -7500, -7500, -6000, -5000; 36000, 0, -7200, -7200, 14400, -5400, -5400, -4320, -3600; -10000, -7200, 9200, -12400, -11200, -9300, -9300, -7440, -6200; -10000, -7200, -12400, 9200, -11200, -9300, -9300, -7440, -6200; -16000, 14400, -11200, -11200, 8000, -8400, -8400, -6720, -5600; -7500, -5400, -9300, -9300, -8400, 9225, -6975, -5580, -4650; -7500, -5400, -9300, -9300, -8400, -6975, 9225, -5580, -4650; -6000, -4320, -7440, -7440, -6720, -5580, -5580, 8496, -3720; -5000, -3600, -6200, -6200, -5600, -4650, -4650, -3720, 7700]
def editedBlock41 : ZMatrix 9 := !![3, 7, -1, -1, -1, -1, -1, -1, -1; 7, 3, -1, -1, 3, -1, -1, -1, -1; -1, -1, 3, -1, -1, -1, -1, -1, -1; -1, -1, -1, 3, -1, -1, -1, -1, -1; -1, 3, -1, -1, 3, -1, -1, -1, -1; -1, -1, -1, -1, -1, 3, -1, -1, -1; -1, -1, -1, -1, -1, -1, 3, -1, -1; -1, -1, -1, -1, -1, -1, -1, 3, -1; -1, -1, -1, -1, -1, -1, -1, -1, 3]
def editedGram41 : ZMatrix 23 := Matrix.of fun i j =>
  if i = j then 23 else editedBlock41 (editedLabel41 i) (editedLabel41 j)

def editedPoly41 (s : Fin 9 → ℤ) : ℤ := (-400) * s 0 * s 0 + (72000) * s 0 * s 1 + (-20000) * s 0 * s 2 + (-20000) * s 0 * s 3 + (-32000) * s 0 * s 4 + (-15000) * s 0 * s 5 + (-15000) * s 0 * s 6 + (-12000) * s 0 * s 7 + (-10000) * s 0 * s 8 + (0) * s 1 * s 1 + (-14400) * s 1 * s 2 + (-14400) * s 1 * s 3 + (28800) * s 1 * s 4 + (-10800) * s 1 * s 5 + (-10800) * s 1 * s 6 + (-8640) * s 1 * s 7 + (-7200) * s 1 * s 8 + (9200) * s 2 * s 2 + (-24800) * s 2 * s 3 + (-22400) * s 2 * s 4 + (-18600) * s 2 * s 5 + (-18600) * s 2 * s 6 + (-14880) * s 2 * s 7 + (-12400) * s 2 * s 8 + (9200) * s 3 * s 3 + (-22400) * s 3 * s 4 + (-18600) * s 3 * s 5 + (-18600) * s 3 * s 6 + (-14880) * s 3 * s 7 + (-12400) * s 3 * s 8 + (8000) * s 4 * s 4 + (-16800) * s 4 * s 5 + (-16800) * s 4 * s 6 + (-13440) * s 4 * s 7 + (-11200) * s 4 * s 8 + (9225) * s 5 * s 5 + (-13950) * s 5 * s 6 + (-11160) * s 5 * s 7 + (-9300) * s 5 * s 8 + (9225) * s 6 * s 6 + (-11160) * s 6 * s 7 + (-9300) * s 6 * s 8 + (8496) * s 7 * s 7 + (-7440) * s 7 * s 8 + (7700) * s 8 * s 8

theorem editedQuad41_expansion (s : Fin 9 → ℤ) : groupedQuad editedCoeff41 s = editedPoly41 s := by
  simp only [groupedQuad, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (((-400) * s 0 * s 0 + ((36000) * s 0 * s 1 + ((-10000) * s 0 * s 2 + ((-10000) * s 0 * s 3 + ((-16000) * s 0 * s 4 + ((-7500) * s 0 * s 5 + ((-7500) * s 0 * s 6 + ((-6000) * s 0 * s 7 + ((-5000) * s 0 * s 8 + 0))))))))) + (((36000) * s 1 * s 0 + ((0) * s 1 * s 1 + ((-7200) * s 1 * s 2 + ((-7200) * s 1 * s 3 + ((14400) * s 1 * s 4 + ((-5400) * s 1 * s 5 + ((-5400) * s 1 * s 6 + ((-4320) * s 1 * s 7 + ((-3600) * s 1 * s 8 + 0))))))))) + (((-10000) * s 2 * s 0 + ((-7200) * s 2 * s 1 + ((9200) * s 2 * s 2 + ((-12400) * s 2 * s 3 + ((-11200) * s 2 * s 4 + ((-9300) * s 2 * s 5 + ((-9300) * s 2 * s 6 + ((-7440) * s 2 * s 7 + ((-6200) * s 2 * s 8 + 0))))))))) + (((-10000) * s 3 * s 0 + ((-7200) * s 3 * s 1 + ((-12400) * s 3 * s 2 + ((9200) * s 3 * s 3 + ((-11200) * s 3 * s 4 + ((-9300) * s 3 * s 5 + ((-9300) * s 3 * s 6 + ((-7440) * s 3 * s 7 + ((-6200) * s 3 * s 8 + 0))))))))) + (((-16000) * s 4 * s 0 + ((14400) * s 4 * s 1 + ((-11200) * s 4 * s 2 + ((-11200) * s 4 * s 3 + ((8000) * s 4 * s 4 + ((-8400) * s 4 * s 5 + ((-8400) * s 4 * s 6 + ((-6720) * s 4 * s 7 + ((-5600) * s 4 * s 8 + 0))))))))) + (((-7500) * s 5 * s 0 + ((-5400) * s 5 * s 1 + ((-9300) * s 5 * s 2 + ((-9300) * s 5 * s 3 + ((-8400) * s 5 * s 4 + ((9225) * s 5 * s 5 + ((-6975) * s 5 * s 6 + ((-5580) * s 5 * s 7 + ((-4650) * s 5 * s 8 + 0))))))))) + (((-7500) * s 6 * s 0 + ((-5400) * s 6 * s 1 + ((-9300) * s 6 * s 2 + ((-9300) * s 6 * s 3 + ((-8400) * s 6 * s 4 + ((-6975) * s 6 * s 5 + ((9225) * s 6 * s 6 + ((-5580) * s 6 * s 7 + ((-4650) * s 6 * s 8 + 0))))))))) + (((-6000) * s 7 * s 0 + ((-4320) * s 7 * s 1 + ((-7440) * s 7 * s 2 + ((-7440) * s 7 * s 3 + ((-6720) * s 7 * s 4 + ((-5580) * s 7 * s 5 + ((-5580) * s 7 * s 6 + ((8496) * s 7 * s 7 + ((-3720) * s 7 * s 8 + 0))))))))) + (((-5000) * s 8 * s 0 + ((-3600) * s 8 * s 1 + ((-6200) * s 8 * s 2 + ((-6200) * s 8 * s 3 + ((-5600) * s 8 * s 4 + ((-4650) * s 8 * s 5 + ((-4650) * s 8 * s 6 + ((-3720) * s 8 * s 7 + ((7700) * s 8 * s 8 + 0))))))))) + 0))))))))) = _
  unfold editedPoly41
  ring

def editedS41 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 2) (x4 : Fin 2) (x5 : Fin 4) (x6 : Fin 4) (x7 : Fin 6) (x8 : Fin 8) : Fin 9 → ℤ := ![2*(x0.val : ℤ)-1, 2*(x1.val : ℤ)-1, 2*(x2.val : ℤ)-1, 2*(x3.val : ℤ)-1, 2*(x4.val : ℤ)-1, 2*(x5.val : ℤ)-3, 2*(x6.val : ℤ)-3, 2*(x7.val : ℤ)-5, 2*(x8.val : ℤ)-7]
def editedProfile41 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 2) (x4 : Fin 2) (x5 : Fin 4) (x6 : Fin 4) (x7 : Fin 6) (x8 : Fin 8) : Prop := editedPoly41 (editedS41 x0 x1 x2 x3 x4 x5 x6 x7 x8) = 388800

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem editedProfile41_modular (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 2) : ∀ (x4 : Fin 2) (x5 : Fin 4) (x6 : Fin 4) (x7 : Fin 6) (x8 : Fin 8),
    editedProfile41 x0 x1 x2 x3 x4 x5 x6 x7 x8 → ((2) * ((editedS41 x0 x1 x2 x3 x4 x5 x6 x7 x8) 0 * (editedS41 x0 x1 x2 x3 x4 x5 x6 x7 x8) 0) + (1) * ((editedS41 x0 x1 x2 x3 x4 x5 x6 x7 x8) 0 * (editedS41 x0 x1 x2 x3 x4 x5 x6 x7 x8) 1)) % 3 = 0 := by
  unfold editedProfile41
  fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;> fin_cases x3 <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem editedInverse41 : editedGram41 * groupedInverse editedLabel41 editedCoeff41 129600 =
    (2592000 : ℤ) • (1 : ZMatrix 23) := by
  have h : ∀ i j : Fin 23, (editedGram41 * groupedInverse editedLabel41 editedCoeff41 129600) i j =
      ((2592000 : ℤ) • (1 : ZMatrix 23)) i j := by
    intro i
    fin_cases i <;> decide +kernel
  ext i j
  exact h i j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem no_editedGram41 {A : ZMatrix 23} (hA : IsSign A) (hd : A.det ≠ 0)
    (hG : gram A = editedGram41) : False := by
  have h0 (j : Fin 23) := label_sum_domain (k := 1) editedLabel41 0 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h1 (j : Fin 23) := label_sum_domain (k := 1) editedLabel41 1 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h2 (j : Fin 23) := label_sum_domain (k := 1) editedLabel41 2 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h3 (j : Fin 23) := label_sum_domain (k := 1) editedLabel41 3 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h4 (j : Fin 23) := label_sum_domain (k := 1) editedLabel41 4 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h5 (j : Fin 23) := label_sum_domain (k := 3) editedLabel41 5 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h6 (j : Fin 23) := label_sum_domain (k := 3) editedLabel41 6 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h7 (j : Fin 23) := label_sum_domain (k := 5) editedLabel41 7 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h8 (j : Fin 23) := label_sum_domain (k := 7) editedLabel41 8 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  let x0 : Fin 23 → Fin 2 := fun j => Classical.choose (h0 j)
  let x1 : Fin 23 → Fin 2 := fun j => Classical.choose (h1 j)
  let x2 : Fin 23 → Fin 2 := fun j => Classical.choose (h2 j)
  let x3 : Fin 23 → Fin 2 := fun j => Classical.choose (h3 j)
  let x4 : Fin 23 → Fin 2 := fun j => Classical.choose (h4 j)
  let x5 : Fin 23 → Fin 4 := fun j => Classical.choose (h5 j)
  let x6 : Fin 23 → Fin 4 := fun j => Classical.choose (h6 j)
  let x7 : Fin 23 → Fin 6 := fun j => Classical.choose (h7 j)
  let x8 : Fin 23 → Fin 8 := fun j => Classical.choose (h8 j)
  have hx0 (j : Fin 23) : labelSum editedLabel41 (fun i => A i j) 0 = 2*((x0 j).val : ℤ)-1 := Classical.choose_spec (h0 j)
  have hx1 (j : Fin 23) : labelSum editedLabel41 (fun i => A i j) 1 = 2*((x1 j).val : ℤ)-1 := Classical.choose_spec (h1 j)
  have hx2 (j : Fin 23) : labelSum editedLabel41 (fun i => A i j) 2 = 2*((x2 j).val : ℤ)-1 := Classical.choose_spec (h2 j)
  have hx3 (j : Fin 23) : labelSum editedLabel41 (fun i => A i j) 3 = 2*((x3 j).val : ℤ)-1 := Classical.choose_spec (h3 j)
  have hx4 (j : Fin 23) : labelSum editedLabel41 (fun i => A i j) 4 = 2*((x4 j).val : ℤ)-1 := Classical.choose_spec (h4 j)
  have hx5 (j : Fin 23) : labelSum editedLabel41 (fun i => A i j) 5 = 2*((x5 j).val : ℤ)-3 := Classical.choose_spec (h5 j)
  have hx6 (j : Fin 23) : labelSum editedLabel41 (fun i => A i j) 6 = 2*((x6 j).val : ℤ)-3 := Classical.choose_spec (h6 j)
  have hx7 (j : Fin 23) : labelSum editedLabel41 (fun i => A i j) 7 = 2*((x7 j).val : ℤ)-5 := Classical.choose_spec (h7 j)
  have hx8 (j : Fin 23) : labelSum editedLabel41 (fun i => A i j) 8 = 2*((x8 j).val : ℤ)-7 := Classical.choose_spec (h8 j)
  have hp (j : Fin 23) : editedProfile41 (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (x7 j) (x8 j) := by
    have he := grouped_profile_equation A editedLabel41 editedCoeff41 129600 hA hd (by rw [hG]; exact editedInverse41) j
    rw [editedQuad41_expansion] at he
    unfold editedPoly41 at he
    rw [hx0 j, hx1 j, hx2 j, hx3 j, hx4 j, hx5 j, hx6 j, hx7 j, hx8 j] at he
    exact he
  have hm0 := label_sum_moment A editedLabel41 0 0
  rw [hG] at hm0
  have hv0 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel41 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel41 k = 0), editedGram41 i k) = (23 : ℤ) := by decide +kernel
  rw [hv0] at hm0
  have hm1 := label_sum_moment A editedLabel41 0 1
  rw [hG] at hm1
  have hv1 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel41 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel41 k = 1), editedGram41 i k) = (7 : ℤ) := by decide +kernel
  rw [hv1] at hm1
  let f : Fin 23 → Fin 2 → ℤ := fun j => ![labelSum editedLabel41 (fun i => A i j) 0 * labelSum editedLabel41 (fun i => A i j) 0, labelSum editedLabel41 (fun i => A i j) 0 * labelSum editedLabel41 (fun i => A i j) 1]
  have hm : ∀ i : Fin 2, (∑ j, f j i) = (![23, 7] : Fin 2 → ℤ) i := by
    intro i
    fin_cases i
    · exact hm0
    · exact hm1
  apply modular_moment_obstruction (![2, 1] : Fin 2 → ℤ) (![23, 7] : Fin 2 → ℤ) f hm
  · intro j
    have h := editedProfile41_modular (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (x7 j) (x8 j) (hp j)
    have hs : (∑ i : Fin 2, (![2, 1] : Fin 2 → ℤ) i * f j i) =
        (2) * (labelSum editedLabel41 (fun i => A i j) 0 * labelSum editedLabel41 (fun i => A i j) 0) + (1) * (labelSum editedLabel41 (fun i => A i j) 0 * labelSum editedLabel41 (fun i => A i j) 1) := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
      change ((2) * (labelSum editedLabel41 (fun i => A i j) 0 * labelSum editedLabel41 (fun i => A i j) 0) + ((1) * (labelSum editedLabel41 (fun i => A i j) 0 * labelSum editedLabel41 (fun i => A i j) 1) + 0)) = _
      ring
    rw [hs, hx0 j, hx1 j]
    exact h
  · norm_num [Fin.sum_univ_succ]

end Hadamard
