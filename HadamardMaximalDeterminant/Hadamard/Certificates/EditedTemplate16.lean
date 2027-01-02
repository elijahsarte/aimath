module

public import Hadamard.Bounds.GroupedInverse
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- R16 representative 16: [1, 3, 4, 5, 5, 5], edited block pair [1, 2].
def editedLabel16 : Fin 23 → Fin 8 := ![2, 0, 3, 3, 1, 4, 4, 4, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7]
def editedCoeff16 : ZMatrix 8 := !![845, -8900, -3250, 2625, -1325, -1950, -1950, -1950; -8900, 720, -3000, -1300, 2500, -1800, -1800, -1800; -3250, -3000, 2820, -2650, -2350, -2180, -2180, -2180; 2625, -1300, -2650, 2885, -1825, -1590, -1590, -1590; -1325, 2500, -2350, -1825, 2765, -1410, -1410, -1410; -1950, -1800, -2180, -1590, -1410, 2564, -1308, -1308; -1950, -1800, -2180, -1590, -1410, -1308, 2564, -1308; -1950, -1800, -2180, -1590, -1410, -1308, -1308, 2564]
def editedBlock16 : ZMatrix 8 := !![3, -5, -1, 3, -1, -1, -1, -1; -5, 3, -1, -1, 3, -1, -1, -1; -1, -1, 3, -1, -1, -1, -1, -1; 3, -1, -1, 3, -1, -1, -1, -1; -1, 3, -1, -1, 3, -1, -1, -1; -1, -1, -1, -1, -1, 3, -1, -1; -1, -1, -1, -1, -1, -1, 3, -1; -1, -1, -1, -1, -1, -1, -1, 3]
def editedGram16 : ZMatrix 23 := Matrix.of fun i j =>
  if i = j then 23 else editedBlock16 (editedLabel16 i) (editedLabel16 j)

def editedPoly16 (s : Fin 8 → ℤ) : ℤ := (845) * s 0 * s 0 + (-17800) * s 0 * s 1 + (-6500) * s 0 * s 2 + (5250) * s 0 * s 3 + (-2650) * s 0 * s 4 + (-3900) * s 0 * s 5 + (-3900) * s 0 * s 6 + (-3900) * s 0 * s 7 + (720) * s 1 * s 1 + (-6000) * s 1 * s 2 + (-2600) * s 1 * s 3 + (5000) * s 1 * s 4 + (-3600) * s 1 * s 5 + (-3600) * s 1 * s 6 + (-3600) * s 1 * s 7 + (2820) * s 2 * s 2 + (-5300) * s 2 * s 3 + (-4700) * s 2 * s 4 + (-4360) * s 2 * s 5 + (-4360) * s 2 * s 6 + (-4360) * s 2 * s 7 + (2885) * s 3 * s 3 + (-3650) * s 3 * s 4 + (-3180) * s 3 * s 5 + (-3180) * s 3 * s 6 + (-3180) * s 3 * s 7 + (2765) * s 4 * s 4 + (-2820) * s 4 * s 5 + (-2820) * s 4 * s 6 + (-2820) * s 4 * s 7 + (2564) * s 5 * s 5 + (-2616) * s 5 * s 6 + (-2616) * s 5 * s 7 + (2564) * s 6 * s 6 + (-2616) * s 6 * s 7 + (2564) * s 7 * s 7

theorem editedQuad16_expansion (s : Fin 8 → ℤ) : groupedQuad editedCoeff16 s = editedPoly16 s := by
  simp only [groupedQuad, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (((845) * s 0 * s 0 + ((-8900) * s 0 * s 1 + ((-3250) * s 0 * s 2 + ((2625) * s 0 * s 3 + ((-1325) * s 0 * s 4 + ((-1950) * s 0 * s 5 + ((-1950) * s 0 * s 6 + ((-1950) * s 0 * s 7 + 0)))))))) + (((-8900) * s 1 * s 0 + ((720) * s 1 * s 1 + ((-3000) * s 1 * s 2 + ((-1300) * s 1 * s 3 + ((2500) * s 1 * s 4 + ((-1800) * s 1 * s 5 + ((-1800) * s 1 * s 6 + ((-1800) * s 1 * s 7 + 0)))))))) + (((-3250) * s 2 * s 0 + ((-3000) * s 2 * s 1 + ((2820) * s 2 * s 2 + ((-2650) * s 2 * s 3 + ((-2350) * s 2 * s 4 + ((-2180) * s 2 * s 5 + ((-2180) * s 2 * s 6 + ((-2180) * s 2 * s 7 + 0)))))))) + (((2625) * s 3 * s 0 + ((-1300) * s 3 * s 1 + ((-2650) * s 3 * s 2 + ((2885) * s 3 * s 3 + ((-1825) * s 3 * s 4 + ((-1590) * s 3 * s 5 + ((-1590) * s 3 * s 6 + ((-1590) * s 3 * s 7 + 0)))))))) + (((-1325) * s 4 * s 0 + ((2500) * s 4 * s 1 + ((-2350) * s 4 * s 2 + ((-1825) * s 4 * s 3 + ((2765) * s 4 * s 4 + ((-1410) * s 4 * s 5 + ((-1410) * s 4 * s 6 + ((-1410) * s 4 * s 7 + 0)))))))) + (((-1950) * s 5 * s 0 + ((-1800) * s 5 * s 1 + ((-2180) * s 5 * s 2 + ((-1590) * s 5 * s 3 + ((-1410) * s 5 * s 4 + ((2564) * s 5 * s 5 + ((-1308) * s 5 * s 6 + ((-1308) * s 5 * s 7 + 0)))))))) + (((-1950) * s 6 * s 0 + ((-1800) * s 6 * s 1 + ((-2180) * s 6 * s 2 + ((-1590) * s 6 * s 3 + ((-1410) * s 6 * s 4 + ((-1308) * s 6 * s 5 + ((2564) * s 6 * s 6 + ((-1308) * s 6 * s 7 + 0)))))))) + (((-1950) * s 7 * s 0 + ((-1800) * s 7 * s 1 + ((-2180) * s 7 * s 2 + ((-1590) * s 7 * s 3 + ((-1410) * s 7 * s 4 + ((-1308) * s 7 * s 5 + ((-1308) * s 7 * s 6 + ((2564) * s 7 * s 7 + 0)))))))) + 0)))))))) = editedPoly16 s
  unfold editedPoly16
  ring

def editedS16 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 3) (x4 : Fin 4) (x5 : Fin 6) (x6 : Fin 6) (x7 : Fin 6) : Fin 8 → ℤ := ![2*(x0.val : ℤ)-1, 2*(x1.val : ℤ)-1, 2*(x2.val : ℤ)-1, 2*(x3.val : ℤ)-2, 2*(x4.val : ℤ)-3, 2*(x5.val : ℤ)-5, 2*(x6.val : ℤ)-5, 2*(x7.val : ℤ)-5]
def editedProfile16 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 3) (x4 : Fin 4) (x5 : Fin 6) (x6 : Fin 6) (x7 : Fin 6) : Prop := editedPoly16 (editedS16 x0 x1 x2 x3 x4 x5 x6 x7) = 116160

set_option maxRecDepth 8192 in
set_option maxHeartbeats 60000000 in
theorem editedProfile16_modular (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) : ∀ (x3 : Fin 3) (x4 : Fin 4) (x5 : Fin 6) (x6 : Fin 6) (x7 : Fin 6),
    editedProfile16 x0 x1 x2 x3 x4 x5 x6 x7 → ((2) * ((editedS16 x0 x1 x2 x3 x4 x5 x6 x7) 0 * (editedS16 x0 x1 x2 x3 x4 x5 x6 x7) 0) + (2) * ((editedS16 x0 x1 x2 x3 x4 x5 x6 x7) 0 * (editedS16 x0 x1 x2 x3 x4 x5 x6 x7) 2) + (1) * ((editedS16 x0 x1 x2 x3 x4 x5 x6 x7) 0 * (editedS16 x0 x1 x2 x3 x4 x5 x6 x7) 4)) % 3 = 0 := by
  unfold editedProfile16
  fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem editedInverse16 : editedGram16 * groupedInverse editedLabel16 editedCoeff16 38720 =
    (774400 : ℤ) • (1 : ZMatrix 23) := by
  have h : ∀ i j : Fin 23, (editedGram16 * groupedInverse editedLabel16 editedCoeff16 38720) i j =
      ((774400 : ℤ) • (1 : ZMatrix 23)) i j := by
    intro i
    fin_cases i <;> decide +kernel
  ext i j
  exact h i j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem no_editedGram16 {A : ZMatrix 23} (hA : IsSign A) (hd : A.det ≠ 0)
    (hG : gram A = editedGram16) : False := by
  have h0 (j : Fin 23) := label_sum_domain (k := 1) editedLabel16 0 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h1 (j : Fin 23) := label_sum_domain (k := 1) editedLabel16 1 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h2 (j : Fin 23) := label_sum_domain (k := 1) editedLabel16 2 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h3 (j : Fin 23) := label_sum_domain (k := 2) editedLabel16 3 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h4 (j : Fin 23) := label_sum_domain (k := 3) editedLabel16 4 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h5 (j : Fin 23) := label_sum_domain (k := 5) editedLabel16 5 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h6 (j : Fin 23) := label_sum_domain (k := 5) editedLabel16 6 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h7 (j : Fin 23) := label_sum_domain (k := 5) editedLabel16 7 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  let x0 : Fin 23 → Fin 2 := fun j => Classical.choose (h0 j)
  let x1 : Fin 23 → Fin 2 := fun j => Classical.choose (h1 j)
  let x2 : Fin 23 → Fin 2 := fun j => Classical.choose (h2 j)
  let x3 : Fin 23 → Fin 3 := fun j => Classical.choose (h3 j)
  let x4 : Fin 23 → Fin 4 := fun j => Classical.choose (h4 j)
  let x5 : Fin 23 → Fin 6 := fun j => Classical.choose (h5 j)
  let x6 : Fin 23 → Fin 6 := fun j => Classical.choose (h6 j)
  let x7 : Fin 23 → Fin 6 := fun j => Classical.choose (h7 j)
  have hx0 (j : Fin 23) : labelSum editedLabel16 (fun i => A i j) 0 = 2*((x0 j).val : ℤ)-1 := Classical.choose_spec (h0 j)
  have hx1 (j : Fin 23) : labelSum editedLabel16 (fun i => A i j) 1 = 2*((x1 j).val : ℤ)-1 := Classical.choose_spec (h1 j)
  have hx2 (j : Fin 23) : labelSum editedLabel16 (fun i => A i j) 2 = 2*((x2 j).val : ℤ)-1 := Classical.choose_spec (h2 j)
  have hx3 (j : Fin 23) : labelSum editedLabel16 (fun i => A i j) 3 = 2*((x3 j).val : ℤ)-2 := Classical.choose_spec (h3 j)
  have hx4 (j : Fin 23) : labelSum editedLabel16 (fun i => A i j) 4 = 2*((x4 j).val : ℤ)-3 := Classical.choose_spec (h4 j)
  have hx5 (j : Fin 23) : labelSum editedLabel16 (fun i => A i j) 5 = 2*((x5 j).val : ℤ)-5 := Classical.choose_spec (h5 j)
  have hx6 (j : Fin 23) : labelSum editedLabel16 (fun i => A i j) 6 = 2*((x6 j).val : ℤ)-5 := Classical.choose_spec (h6 j)
  have hx7 (j : Fin 23) : labelSum editedLabel16 (fun i => A i j) 7 = 2*((x7 j).val : ℤ)-5 := Classical.choose_spec (h7 j)
  have hp (j : Fin 23) : editedProfile16 (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (x7 j) := by
    have he := grouped_profile_equation A editedLabel16 editedCoeff16 38720 hA hd (by rw [hG]; exact editedInverse16) j
    rw [editedQuad16_expansion] at he
    unfold editedPoly16 at he
    rw [hx0 j, hx1 j, hx2 j, hx3 j, hx4 j, hx5 j, hx6 j, hx7 j] at he
    exact he
  have hm0 := label_sum_moment A editedLabel16 0 0
  rw [hG] at hm0
  have hv0 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel16 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel16 k = 0), editedGram16 i k) = (23 : ℤ) := by decide +kernel
  rw [hv0] at hm0
  have hm1 := label_sum_moment A editedLabel16 0 2
  rw [hG] at hm1
  have hv1 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel16 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel16 k = 2), editedGram16 i k) = (-1 : ℤ) := by decide +kernel
  rw [hv1] at hm1
  have hm2 := label_sum_moment A editedLabel16 0 4
  rw [hG] at hm2
  have hv2 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel16 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel16 k = 4), editedGram16 i k) = (-3 : ℤ) := by decide +kernel
  rw [hv2] at hm2
  let f : Fin 23 → Fin 3 → ℤ := fun j => ![labelSum editedLabel16 (fun i => A i j) 0 * labelSum editedLabel16 (fun i => A i j) 0, labelSum editedLabel16 (fun i => A i j) 0 * labelSum editedLabel16 (fun i => A i j) 2, labelSum editedLabel16 (fun i => A i j) 0 * labelSum editedLabel16 (fun i => A i j) 4]
  have hm : ∀ i : Fin 3, (∑ j, f j i) = (![23, -1, -3] : Fin 3 → ℤ) i := by
    intro i
    fin_cases i
    · exact hm0
    · exact hm1
    · exact hm2
  apply modular_moment_obstruction (![2, 2, 1] : Fin 3 → ℤ) (![23, -1, -3] : Fin 3 → ℤ) f hm
  · intro j
    have h := editedProfile16_modular (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (x7 j) (hp j)
    have hs : (∑ i : Fin 3, (![2, 2, 1] : Fin 3 → ℤ) i * f j i) =
        (2) * (labelSum editedLabel16 (fun i => A i j) 0 * labelSum editedLabel16 (fun i => A i j) 0) + (2) * (labelSum editedLabel16 (fun i => A i j) 0 * labelSum editedLabel16 (fun i => A i j) 2) + (1) * (labelSum editedLabel16 (fun i => A i j) 0 * labelSum editedLabel16 (fun i => A i j) 4) := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
      change ((2) * (labelSum editedLabel16 (fun i => A i j) 0 * labelSum editedLabel16 (fun i => A i j) 0) + ((2) * (labelSum editedLabel16 (fun i => A i j) 0 * labelSum editedLabel16 (fun i => A i j) 2) + ((1) * (labelSum editedLabel16 (fun i => A i j) 0 * labelSum editedLabel16 (fun i => A i j) 4) + 0))) = _
      ring
    rw [hs, hx0 j, hx2 j, hx4 j]
    exact h
  · norm_num [Fin.sum_univ_succ]

end Hadamard
