module

public import Hadamard.Bounds.GroupedInverse
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- R16 representative 19: [1, 2, 2, 2, 2, 5, 9], edited block pair [0, 1].
def editedLabel19 : Fin 23 → Fin 8 := ![0, 1, 2, 3, 3, 4, 4, 5, 5, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7]
def editedCoeff19 : ZMatrix 8 := !![1960, 2450, -2450, -1750, -1750, -1750, -1225, -875; 2450, 1960, 2450, -1400, -1400, -1400, -980, -700; -2450, 2450, 1960, -1750, -1750, -1750, -1225, -875; -1750, -1400, -1750, 2080, -1700, -1700, -1190, -850; -1750, -1400, -1750, -1700, 2080, -1700, -1190, -850; -1750, -1400, -1750, -1700, -1700, 2080, -1190, -850; -1225, -980, -1225, -1190, -1190, -1190, 1813, -595; -875, -700, -875, -850, -850, -850, -595, 1465]
def editedBlock19 : ZMatrix 8 := !![3, 3, -1, -1, -1, -1, -1, -1; 3, 3, 3, -1, -1, -1, -1, -1; -1, 3, 3, -1, -1, -1, -1, -1; -1, -1, -1, 3, -1, -1, -1, -1; -1, -1, -1, -1, 3, -1, -1, -1; -1, -1, -1, -1, -1, 3, -1, -1; -1, -1, -1, -1, -1, -1, 3, -1; -1, -1, -1, -1, -1, -1, -1, 3]
def editedGram19 : ZMatrix 23 := Matrix.of fun i j =>
  if i = j then 23 else editedBlock19 (editedLabel19 i) (editedLabel19 j)

def editedPoly19 (s : Fin 8 → ℤ) : ℤ := (1960) * s 0 * s 0 + (4900) * s 0 * s 1 + (-4900) * s 0 * s 2 + (-3500) * s 0 * s 3 + (-3500) * s 0 * s 4 + (-3500) * s 0 * s 5 + (-2450) * s 0 * s 6 + (-1750) * s 0 * s 7 + (1960) * s 1 * s 1 + (4900) * s 1 * s 2 + (-2800) * s 1 * s 3 + (-2800) * s 1 * s 4 + (-2800) * s 1 * s 5 + (-1960) * s 1 * s 6 + (-1400) * s 1 * s 7 + (1960) * s 2 * s 2 + (-3500) * s 2 * s 3 + (-3500) * s 2 * s 4 + (-3500) * s 2 * s 5 + (-2450) * s 2 * s 6 + (-1750) * s 2 * s 7 + (2080) * s 3 * s 3 + (-3400) * s 3 * s 4 + (-3400) * s 3 * s 5 + (-2380) * s 3 * s 6 + (-1700) * s 3 * s 7 + (2080) * s 4 * s 4 + (-3400) * s 4 * s 5 + (-2380) * s 4 * s 6 + (-1700) * s 4 * s 7 + (2080) * s 5 * s 5 + (-2380) * s 5 * s 6 + (-1700) * s 5 * s 7 + (1813) * s 6 * s 6 + (-1190) * s 6 * s 7 + (1465) * s 7 * s 7

theorem editedQuad19_expansion (s : Fin 8 → ℤ) : groupedQuad editedCoeff19 s = editedPoly19 s := by
  simp only [groupedQuad, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (((1960) * s 0 * s 0 + ((2450) * s 0 * s 1 + ((-2450) * s 0 * s 2 + ((-1750) * s 0 * s 3 + ((-1750) * s 0 * s 4 + ((-1750) * s 0 * s 5 + ((-1225) * s 0 * s 6 + ((-875) * s 0 * s 7 + 0)))))))) + (((2450) * s 1 * s 0 + ((1960) * s 1 * s 1 + ((2450) * s 1 * s 2 + ((-1400) * s 1 * s 3 + ((-1400) * s 1 * s 4 + ((-1400) * s 1 * s 5 + ((-980) * s 1 * s 6 + ((-700) * s 1 * s 7 + 0)))))))) + (((-2450) * s 2 * s 0 + ((2450) * s 2 * s 1 + ((1960) * s 2 * s 2 + ((-1750) * s 2 * s 3 + ((-1750) * s 2 * s 4 + ((-1750) * s 2 * s 5 + ((-1225) * s 2 * s 6 + ((-875) * s 2 * s 7 + 0)))))))) + (((-1750) * s 3 * s 0 + ((-1400) * s 3 * s 1 + ((-1750) * s 3 * s 2 + ((2080) * s 3 * s 3 + ((-1700) * s 3 * s 4 + ((-1700) * s 3 * s 5 + ((-1190) * s 3 * s 6 + ((-850) * s 3 * s 7 + 0)))))))) + (((-1750) * s 4 * s 0 + ((-1400) * s 4 * s 1 + ((-1750) * s 4 * s 2 + ((-1700) * s 4 * s 3 + ((2080) * s 4 * s 4 + ((-1700) * s 4 * s 5 + ((-1190) * s 4 * s 6 + ((-850) * s 4 * s 7 + 0)))))))) + (((-1750) * s 5 * s 0 + ((-1400) * s 5 * s 1 + ((-1750) * s 5 * s 2 + ((-1700) * s 5 * s 3 + ((-1700) * s 5 * s 4 + ((2080) * s 5 * s 5 + ((-1190) * s 5 * s 6 + ((-850) * s 5 * s 7 + 0)))))))) + (((-1225) * s 6 * s 0 + ((-980) * s 6 * s 1 + ((-1225) * s 6 * s 2 + ((-1190) * s 6 * s 3 + ((-1190) * s 6 * s 4 + ((-1190) * s 6 * s 5 + ((1813) * s 6 * s 6 + ((-595) * s 6 * s 7 + 0)))))))) + (((-875) * s 7 * s 0 + ((-700) * s 7 * s 1 + ((-875) * s 7 * s 2 + ((-850) * s 7 * s 3 + ((-850) * s 7 * s 4 + ((-850) * s 7 * s 5 + ((-595) * s 7 * s 6 + ((1465) * s 7 * s 7 + 0)))))))) + 0)))))))) = editedPoly19 s
  unfold editedPoly19
  ring

def editedS19 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 3) (x4 : Fin 3) (x5 : Fin 3) (x6 : Fin 6) (x7 : Fin 10) : Fin 8 → ℤ := ![2*(x0.val : ℤ)-1, 2*(x1.val : ℤ)-1, 2*(x2.val : ℤ)-1, 2*(x3.val : ℤ)-2, 2*(x4.val : ℤ)-2, 2*(x5.val : ℤ)-2, 2*(x6.val : ℤ)-5, 2*(x7.val : ℤ)-9]
def editedProfile19 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 3) (x4 : Fin 3) (x5 : Fin 3) (x6 : Fin 6) (x7 : Fin 10) : Prop := editedPoly19 (editedS19 x0 x1 x2 x3 x4 x5 x6 x7) = 79380

set_option maxRecDepth 8192 in
set_option maxHeartbeats 60000000 in
theorem editedProfile19_modular (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) : ∀ (x3 : Fin 3) (x4 : Fin 3) (x5 : Fin 3) (x6 : Fin 6) (x7 : Fin 10),
    editedProfile19 x0 x1 x2 x3 x4 x5 x6 x7 → ((2) * ((editedS19 x0 x1 x2 x3 x4 x5 x6 x7) 0 * (editedS19 x0 x1 x2 x3 x4 x5 x6 x7) 0) + (1) * ((editedS19 x0 x1 x2 x3 x4 x5 x6 x7) 0 * (editedS19 x0 x1 x2 x3 x4 x5 x6 x7) 1)) % 3 = 0 := by
  unfold editedProfile19
  fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem editedInverse19 : editedGram19 * groupedInverse editedLabel19 editedCoeff19 26460 =
    (529200 : ℤ) • (1 : ZMatrix 23) := by
  have h : ∀ i j : Fin 23, (editedGram19 * groupedInverse editedLabel19 editedCoeff19 26460) i j =
      ((529200 : ℤ) • (1 : ZMatrix 23)) i j := by
    intro i
    fin_cases i <;> decide +kernel
  ext i j
  exact h i j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem no_editedGram19 {A : ZMatrix 23} (hA : IsSign A) (hd : A.det ≠ 0)
    (hG : gram A = editedGram19) : False := by
  have h0 (j : Fin 23) := label_sum_domain (k := 1) editedLabel19 0 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h1 (j : Fin 23) := label_sum_domain (k := 1) editedLabel19 1 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h2 (j : Fin 23) := label_sum_domain (k := 1) editedLabel19 2 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h3 (j : Fin 23) := label_sum_domain (k := 2) editedLabel19 3 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h4 (j : Fin 23) := label_sum_domain (k := 2) editedLabel19 4 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h5 (j : Fin 23) := label_sum_domain (k := 2) editedLabel19 5 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h6 (j : Fin 23) := label_sum_domain (k := 5) editedLabel19 6 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h7 (j : Fin 23) := label_sum_domain (k := 9) editedLabel19 7 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  let x0 : Fin 23 → Fin 2 := fun j => Classical.choose (h0 j)
  let x1 : Fin 23 → Fin 2 := fun j => Classical.choose (h1 j)
  let x2 : Fin 23 → Fin 2 := fun j => Classical.choose (h2 j)
  let x3 : Fin 23 → Fin 3 := fun j => Classical.choose (h3 j)
  let x4 : Fin 23 → Fin 3 := fun j => Classical.choose (h4 j)
  let x5 : Fin 23 → Fin 3 := fun j => Classical.choose (h5 j)
  let x6 : Fin 23 → Fin 6 := fun j => Classical.choose (h6 j)
  let x7 : Fin 23 → Fin 10 := fun j => Classical.choose (h7 j)
  have hx0 (j : Fin 23) : labelSum editedLabel19 (fun i => A i j) 0 = 2*((x0 j).val : ℤ)-1 := Classical.choose_spec (h0 j)
  have hx1 (j : Fin 23) : labelSum editedLabel19 (fun i => A i j) 1 = 2*((x1 j).val : ℤ)-1 := Classical.choose_spec (h1 j)
  have hx2 (j : Fin 23) : labelSum editedLabel19 (fun i => A i j) 2 = 2*((x2 j).val : ℤ)-1 := Classical.choose_spec (h2 j)
  have hx3 (j : Fin 23) : labelSum editedLabel19 (fun i => A i j) 3 = 2*((x3 j).val : ℤ)-2 := Classical.choose_spec (h3 j)
  have hx4 (j : Fin 23) : labelSum editedLabel19 (fun i => A i j) 4 = 2*((x4 j).val : ℤ)-2 := Classical.choose_spec (h4 j)
  have hx5 (j : Fin 23) : labelSum editedLabel19 (fun i => A i j) 5 = 2*((x5 j).val : ℤ)-2 := Classical.choose_spec (h5 j)
  have hx6 (j : Fin 23) : labelSum editedLabel19 (fun i => A i j) 6 = 2*((x6 j).val : ℤ)-5 := Classical.choose_spec (h6 j)
  have hx7 (j : Fin 23) : labelSum editedLabel19 (fun i => A i j) 7 = 2*((x7 j).val : ℤ)-9 := Classical.choose_spec (h7 j)
  have hp (j : Fin 23) : editedProfile19 (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (x7 j) := by
    have he := grouped_profile_equation A editedLabel19 editedCoeff19 26460 hA hd (by rw [hG]; exact editedInverse19) j
    rw [editedQuad19_expansion] at he
    unfold editedPoly19 at he
    rw [hx0 j, hx1 j, hx2 j, hx3 j, hx4 j, hx5 j, hx6 j, hx7 j] at he
    exact he
  have hm0 := label_sum_moment A editedLabel19 0 0
  rw [hG] at hm0
  have hv0 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel19 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel19 k = 0), editedGram19 i k) = (23 : ℤ) := by decide +kernel
  rw [hv0] at hm0
  have hm1 := label_sum_moment A editedLabel19 0 1
  rw [hG] at hm1
  have hv1 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel19 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel19 k = 1), editedGram19 i k) = (3 : ℤ) := by decide +kernel
  rw [hv1] at hm1
  let f : Fin 23 → Fin 2 → ℤ := fun j => ![labelSum editedLabel19 (fun i => A i j) 0 * labelSum editedLabel19 (fun i => A i j) 0, labelSum editedLabel19 (fun i => A i j) 0 * labelSum editedLabel19 (fun i => A i j) 1]
  have hm : ∀ i : Fin 2, (∑ j, f j i) = (![23, 3] : Fin 2 → ℤ) i := by
    intro i
    fin_cases i
    · exact hm0
    · exact hm1
  apply modular_moment_obstruction (![2, 1] : Fin 2 → ℤ) (![23, 3] : Fin 2 → ℤ) f hm
  · intro j
    have h := editedProfile19_modular (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (x7 j) (hp j)
    have hs : (∑ i : Fin 2, (![2, 1] : Fin 2 → ℤ) i * f j i) =
        (2) * (labelSum editedLabel19 (fun i => A i j) 0 * labelSum editedLabel19 (fun i => A i j) 0) + (1) * (labelSum editedLabel19 (fun i => A i j) 0 * labelSum editedLabel19 (fun i => A i j) 1) := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
      change ((2) * (labelSum editedLabel19 (fun i => A i j) 0 * labelSum editedLabel19 (fun i => A i j) 0) + ((1) * (labelSum editedLabel19 (fun i => A i j) 0 * labelSum editedLabel19 (fun i => A i j) 1) + 0)) = _
      ring
    rw [hs, hx0 j, hx1 j]
    exact h
  · norm_num [Fin.sum_univ_succ]

end Hadamard
