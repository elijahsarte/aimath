module

public import Hadamard.Bounds.GroupedInverse
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- R16 representative 27: [1, 2, 2, 2, 4, 5, 7], edited block pair [1, 1].
def editedLabel27 : Fin 23 → Fin 8 := ![2, 0, 1, 3, 3, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7]
def editedCoeff27 : ZMatrix 8 := !![-2490, -103350, -44100, -37800, -37800, -29400, -26460, -22050; -103350, -2490, -44100, -37800, -37800, -29400, -26460, -22050; -44100, -44100, 22085, -31500, -31500, -24500, -22050, -18375; -37800, -37800, -31500, 23430, -27000, -21000, -18900, -15750; -37800, -37800, -31500, -27000, 23430, -21000, -18900, -15750; -29400, -29400, -24500, -21000, -21000, 22890, -14700, -12250; -26460, -26460, -22050, -18900, -18900, -14700, 22071, -11025; -22050, -22050, -18375, -15750, -15750, -12250, -11025, 20230]
def editedBlock27 : ZMatrix 8 := !![3, -5, -1, -1, -1, -1, -1, -1; -5, 3, -1, -1, -1, -1, -1, -1; -1, -1, 3, -1, -1, -1, -1, -1; -1, -1, -1, 3, -1, -1, -1, -1; -1, -1, -1, -1, 3, -1, -1, -1; -1, -1, -1, -1, -1, 3, -1, -1; -1, -1, -1, -1, -1, -1, 3, -1; -1, -1, -1, -1, -1, -1, -1, 3]
def editedGram27 : ZMatrix 23 := Matrix.of fun i j =>
  if i = j then 23 else editedBlock27 (editedLabel27 i) (editedLabel27 j)

def editedPoly27 (s : Fin 8 → ℤ) : ℤ := (-2490) * s 0 * s 0 + (-206700) * s 0 * s 1 + (-88200) * s 0 * s 2 + (-75600) * s 0 * s 3 + (-75600) * s 0 * s 4 + (-58800) * s 0 * s 5 + (-52920) * s 0 * s 6 + (-44100) * s 0 * s 7 + (-2490) * s 1 * s 1 + (-88200) * s 1 * s 2 + (-75600) * s 1 * s 3 + (-75600) * s 1 * s 4 + (-58800) * s 1 * s 5 + (-52920) * s 1 * s 6 + (-44100) * s 1 * s 7 + (22085) * s 2 * s 2 + (-63000) * s 2 * s 3 + (-63000) * s 2 * s 4 + (-49000) * s 2 * s 5 + (-44100) * s 2 * s 6 + (-36750) * s 2 * s 7 + (23430) * s 3 * s 3 + (-54000) * s 3 * s 4 + (-42000) * s 3 * s 5 + (-37800) * s 3 * s 6 + (-31500) * s 3 * s 7 + (23430) * s 4 * s 4 + (-42000) * s 4 * s 5 + (-37800) * s 4 * s 6 + (-31500) * s 4 * s 7 + (22890) * s 5 * s 5 + (-29400) * s 5 * s 6 + (-24500) * s 5 * s 7 + (22071) * s 6 * s 6 + (-22050) * s 6 * s 7 + (20230) * s 7 * s 7

theorem editedQuad27_expansion (s : Fin 8 → ℤ) : groupedQuad editedCoeff27 s = editedPoly27 s := by
  simp only [groupedQuad, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (((-2490) * s 0 * s 0 + ((-103350) * s 0 * s 1 + ((-44100) * s 0 * s 2 + ((-37800) * s 0 * s 3 + ((-37800) * s 0 * s 4 + ((-29400) * s 0 * s 5 + ((-26460) * s 0 * s 6 + ((-22050) * s 0 * s 7 + 0)))))))) + (((-103350) * s 1 * s 0 + ((-2490) * s 1 * s 1 + ((-44100) * s 1 * s 2 + ((-37800) * s 1 * s 3 + ((-37800) * s 1 * s 4 + ((-29400) * s 1 * s 5 + ((-26460) * s 1 * s 6 + ((-22050) * s 1 * s 7 + 0)))))))) + (((-44100) * s 2 * s 0 + ((-44100) * s 2 * s 1 + ((22085) * s 2 * s 2 + ((-31500) * s 2 * s 3 + ((-31500) * s 2 * s 4 + ((-24500) * s 2 * s 5 + ((-22050) * s 2 * s 6 + ((-18375) * s 2 * s 7 + 0)))))))) + (((-37800) * s 3 * s 0 + ((-37800) * s 3 * s 1 + ((-31500) * s 3 * s 2 + ((23430) * s 3 * s 3 + ((-27000) * s 3 * s 4 + ((-21000) * s 3 * s 5 + ((-18900) * s 3 * s 6 + ((-15750) * s 3 * s 7 + 0)))))))) + (((-37800) * s 4 * s 0 + ((-37800) * s 4 * s 1 + ((-31500) * s 4 * s 2 + ((-27000) * s 4 * s 3 + ((23430) * s 4 * s 4 + ((-21000) * s 4 * s 5 + ((-18900) * s 4 * s 6 + ((-15750) * s 4 * s 7 + 0)))))))) + (((-29400) * s 5 * s 0 + ((-29400) * s 5 * s 1 + ((-24500) * s 5 * s 2 + ((-21000) * s 5 * s 3 + ((-21000) * s 5 * s 4 + ((22890) * s 5 * s 5 + ((-14700) * s 5 * s 6 + ((-12250) * s 5 * s 7 + 0)))))))) + (((-26460) * s 6 * s 0 + ((-26460) * s 6 * s 1 + ((-22050) * s 6 * s 2 + ((-18900) * s 6 * s 3 + ((-18900) * s 6 * s 4 + ((-14700) * s 6 * s 5 + ((22071) * s 6 * s 6 + ((-11025) * s 6 * s 7 + 0)))))))) + (((-22050) * s 7 * s 0 + ((-22050) * s 7 * s 1 + ((-18375) * s 7 * s 2 + ((-15750) * s 7 * s 3 + ((-15750) * s 7 * s 4 + ((-12250) * s 7 * s 5 + ((-11025) * s 7 * s 6 + ((20230) * s 7 * s 7 + 0)))))))) + 0)))))))) = editedPoly27 s
  unfold editedPoly27
  ring

def editedS27 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 3) (x4 : Fin 3) (x5 : Fin 5) (x6 : Fin 6) (x7 : Fin 8) : Fin 8 → ℤ := ![2*(x0.val : ℤ)-1, 2*(x1.val : ℤ)-1, 2*(x2.val : ℤ)-1, 2*(x3.val : ℤ)-2, 2*(x4.val : ℤ)-2, 2*(x5.val : ℤ)-4, 2*(x6.val : ℤ)-5, 2*(x7.val : ℤ)-7]
def editedProfile27 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 3) (x4 : Fin 3) (x5 : Fin 5) (x6 : Fin 6) (x7 : Fin 8) : Prop := editedPoly27 (editedS27 x0 x1 x2 x3 x4 x5 x6 x7) = 1059030

set_option maxRecDepth 8192 in
set_option maxHeartbeats 60000000 in
theorem editedProfile27_modular (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) : ∀ (x3 : Fin 3) (x4 : Fin 3) (x5 : Fin 5) (x6 : Fin 6) (x7 : Fin 8),
    editedProfile27 x0 x1 x2 x3 x4 x5 x6 x7 → ((2) * ((editedS27 x0 x1 x2 x3 x4 x5 x6 x7) 0 * (editedS27 x0 x1 x2 x3 x4 x5 x6 x7) 0) + (1) * ((editedS27 x0 x1 x2 x3 x4 x5 x6 x7) 0 * (editedS27 x0 x1 x2 x3 x4 x5 x6 x7) 1)) % 3 = 0 := by
  unfold editedProfile27
  fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem editedInverse27 : editedGram27 * groupedInverse editedLabel27 editedCoeff27 353010 =
    (7060200 : ℤ) • (1 : ZMatrix 23) := by
  have h : ∀ i j : Fin 23, (editedGram27 * groupedInverse editedLabel27 editedCoeff27 353010) i j =
      ((7060200 : ℤ) • (1 : ZMatrix 23)) i j := by
    intro i
    fin_cases i <;> decide +kernel
  ext i j
  exact h i j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem no_editedGram27 {A : ZMatrix 23} (hA : IsSign A) (hd : A.det ≠ 0)
    (hG : gram A = editedGram27) : False := by
  have h0 (j : Fin 23) := label_sum_domain (k := 1) editedLabel27 0 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h1 (j : Fin 23) := label_sum_domain (k := 1) editedLabel27 1 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h2 (j : Fin 23) := label_sum_domain (k := 1) editedLabel27 2 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h3 (j : Fin 23) := label_sum_domain (k := 2) editedLabel27 3 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h4 (j : Fin 23) := label_sum_domain (k := 2) editedLabel27 4 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h5 (j : Fin 23) := label_sum_domain (k := 4) editedLabel27 5 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h6 (j : Fin 23) := label_sum_domain (k := 5) editedLabel27 6 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h7 (j : Fin 23) := label_sum_domain (k := 7) editedLabel27 7 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  let x0 : Fin 23 → Fin 2 := fun j => Classical.choose (h0 j)
  let x1 : Fin 23 → Fin 2 := fun j => Classical.choose (h1 j)
  let x2 : Fin 23 → Fin 2 := fun j => Classical.choose (h2 j)
  let x3 : Fin 23 → Fin 3 := fun j => Classical.choose (h3 j)
  let x4 : Fin 23 → Fin 3 := fun j => Classical.choose (h4 j)
  let x5 : Fin 23 → Fin 5 := fun j => Classical.choose (h5 j)
  let x6 : Fin 23 → Fin 6 := fun j => Classical.choose (h6 j)
  let x7 : Fin 23 → Fin 8 := fun j => Classical.choose (h7 j)
  have hx0 (j : Fin 23) : labelSum editedLabel27 (fun i => A i j) 0 = 2*((x0 j).val : ℤ)-1 := Classical.choose_spec (h0 j)
  have hx1 (j : Fin 23) : labelSum editedLabel27 (fun i => A i j) 1 = 2*((x1 j).val : ℤ)-1 := Classical.choose_spec (h1 j)
  have hx2 (j : Fin 23) : labelSum editedLabel27 (fun i => A i j) 2 = 2*((x2 j).val : ℤ)-1 := Classical.choose_spec (h2 j)
  have hx3 (j : Fin 23) : labelSum editedLabel27 (fun i => A i j) 3 = 2*((x3 j).val : ℤ)-2 := Classical.choose_spec (h3 j)
  have hx4 (j : Fin 23) : labelSum editedLabel27 (fun i => A i j) 4 = 2*((x4 j).val : ℤ)-2 := Classical.choose_spec (h4 j)
  have hx5 (j : Fin 23) : labelSum editedLabel27 (fun i => A i j) 5 = 2*((x5 j).val : ℤ)-4 := Classical.choose_spec (h5 j)
  have hx6 (j : Fin 23) : labelSum editedLabel27 (fun i => A i j) 6 = 2*((x6 j).val : ℤ)-5 := Classical.choose_spec (h6 j)
  have hx7 (j : Fin 23) : labelSum editedLabel27 (fun i => A i j) 7 = 2*((x7 j).val : ℤ)-7 := Classical.choose_spec (h7 j)
  have hp (j : Fin 23) : editedProfile27 (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (x7 j) := by
    have he := grouped_profile_equation A editedLabel27 editedCoeff27 353010 hA hd (by rw [hG]; exact editedInverse27) j
    rw [editedQuad27_expansion] at he
    unfold editedPoly27 at he
    rw [hx0 j, hx1 j, hx2 j, hx3 j, hx4 j, hx5 j, hx6 j, hx7 j] at he
    exact he
  have hm0 := label_sum_moment A editedLabel27 0 0
  rw [hG] at hm0
  have hv0 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel27 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel27 k = 0), editedGram27 i k) = (23 : ℤ) := by decide +kernel
  rw [hv0] at hm0
  have hm1 := label_sum_moment A editedLabel27 0 1
  rw [hG] at hm1
  have hv1 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel27 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel27 k = 1), editedGram27 i k) = (-5 : ℤ) := by decide +kernel
  rw [hv1] at hm1
  let f : Fin 23 → Fin 2 → ℤ := fun j => ![labelSum editedLabel27 (fun i => A i j) 0 * labelSum editedLabel27 (fun i => A i j) 0, labelSum editedLabel27 (fun i => A i j) 0 * labelSum editedLabel27 (fun i => A i j) 1]
  have hm : ∀ i : Fin 2, (∑ j, f j i) = (![23, -5] : Fin 2 → ℤ) i := by
    intro i
    fin_cases i
    · exact hm0
    · exact hm1
  apply modular_moment_obstruction (![2, 1] : Fin 2 → ℤ) (![23, -5] : Fin 2 → ℤ) f hm
  · intro j
    have h := editedProfile27_modular (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (x7 j) (hp j)
    have hs : (∑ i : Fin 2, (![2, 1] : Fin 2 → ℤ) i * f j i) =
        (2) * (labelSum editedLabel27 (fun i => A i j) 0 * labelSum editedLabel27 (fun i => A i j) 0) + (1) * (labelSum editedLabel27 (fun i => A i j) 0 * labelSum editedLabel27 (fun i => A i j) 1) := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
      change ((2) * (labelSum editedLabel27 (fun i => A i j) 0 * labelSum editedLabel27 (fun i => A i j) 0) + ((1) * (labelSum editedLabel27 (fun i => A i j) 0 * labelSum editedLabel27 (fun i => A i j) 1) + 0)) = _
      ring
    rw [hs, hx0 j, hx1 j]
    exact h
  · norm_num [Fin.sum_univ_succ]

end Hadamard
