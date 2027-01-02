module

public import Hadamard.Bounds.GroupedInverse
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- R16 representative 23: [1, 1, 1, 1, 1, 6, 6, 6], edited block pair [0, 1].
def editedLabel23 : Fin 23 → Fin 8 := ![0, 1, 2, 3, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7]
def editedCoeff23 : ZMatrix 8 := !![3762, 3762, -3630, -3630, -3630, -1980, -1980, -1980; 3762, 3762, -3630, -3630, -3630, -1980, -1980, -1980; -3630, -3630, 3784, -4235, -4235, -2310, -2310, -2310; -3630, -3630, -4235, 3784, -4235, -2310, -2310, -2310; -3630, -3630, -4235, -4235, 3784, -2310, -2310, -2310; -1980, -1980, -2310, -2310, -2310, 3114, -1260, -1260; -1980, -1980, -2310, -2310, -2310, -1260, 3114, -1260; -1980, -1980, -2310, -2310, -2310, -1260, -1260, 3114]
def editedBlock23 : ZMatrix 8 := !![3, 3, -1, -1, -1, -1, -1, -1; 3, 3, -1, -1, -1, -1, -1, -1; -1, -1, 3, -1, -1, -1, -1, -1; -1, -1, -1, 3, -1, -1, -1, -1; -1, -1, -1, -1, 3, -1, -1, -1; -1, -1, -1, -1, -1, 3, -1, -1; -1, -1, -1, -1, -1, -1, 3, -1; -1, -1, -1, -1, -1, -1, -1, 3]
def editedGram23 : ZMatrix 23 := Matrix.of fun i j =>
  if i = j then 23 else editedBlock23 (editedLabel23 i) (editedLabel23 j)

def editedPoly23 (s : Fin 8 → ℤ) : ℤ := (3762) * s 0 * s 0 + (7524) * s 0 * s 1 + (-7260) * s 0 * s 2 + (-7260) * s 0 * s 3 + (-7260) * s 0 * s 4 + (-3960) * s 0 * s 5 + (-3960) * s 0 * s 6 + (-3960) * s 0 * s 7 + (3762) * s 1 * s 1 + (-7260) * s 1 * s 2 + (-7260) * s 1 * s 3 + (-7260) * s 1 * s 4 + (-3960) * s 1 * s 5 + (-3960) * s 1 * s 6 + (-3960) * s 1 * s 7 + (3784) * s 2 * s 2 + (-8470) * s 2 * s 3 + (-8470) * s 2 * s 4 + (-4620) * s 2 * s 5 + (-4620) * s 2 * s 6 + (-4620) * s 2 * s 7 + (3784) * s 3 * s 3 + (-8470) * s 3 * s 4 + (-4620) * s 3 * s 5 + (-4620) * s 3 * s 6 + (-4620) * s 3 * s 7 + (3784) * s 4 * s 4 + (-4620) * s 4 * s 5 + (-4620) * s 4 * s 6 + (-4620) * s 4 * s 7 + (3114) * s 5 * s 5 + (-2520) * s 5 * s 6 + (-2520) * s 5 * s 7 + (3114) * s 6 * s 6 + (-2520) * s 6 * s 7 + (3114) * s 7 * s 7

theorem editedQuad23_expansion (s : Fin 8 → ℤ) : groupedQuad editedCoeff23 s = editedPoly23 s := by
  simp only [groupedQuad, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (((3762) * s 0 * s 0 + ((3762) * s 0 * s 1 + ((-3630) * s 0 * s 2 + ((-3630) * s 0 * s 3 + ((-3630) * s 0 * s 4 + ((-1980) * s 0 * s 5 + ((-1980) * s 0 * s 6 + ((-1980) * s 0 * s 7 + 0)))))))) + (((3762) * s 1 * s 0 + ((3762) * s 1 * s 1 + ((-3630) * s 1 * s 2 + ((-3630) * s 1 * s 3 + ((-3630) * s 1 * s 4 + ((-1980) * s 1 * s 5 + ((-1980) * s 1 * s 6 + ((-1980) * s 1 * s 7 + 0)))))))) + (((-3630) * s 2 * s 0 + ((-3630) * s 2 * s 1 + ((3784) * s 2 * s 2 + ((-4235) * s 2 * s 3 + ((-4235) * s 2 * s 4 + ((-2310) * s 2 * s 5 + ((-2310) * s 2 * s 6 + ((-2310) * s 2 * s 7 + 0)))))))) + (((-3630) * s 3 * s 0 + ((-3630) * s 3 * s 1 + ((-4235) * s 3 * s 2 + ((3784) * s 3 * s 3 + ((-4235) * s 3 * s 4 + ((-2310) * s 3 * s 5 + ((-2310) * s 3 * s 6 + ((-2310) * s 3 * s 7 + 0)))))))) + (((-3630) * s 4 * s 0 + ((-3630) * s 4 * s 1 + ((-4235) * s 4 * s 2 + ((-4235) * s 4 * s 3 + ((3784) * s 4 * s 4 + ((-2310) * s 4 * s 5 + ((-2310) * s 4 * s 6 + ((-2310) * s 4 * s 7 + 0)))))))) + (((-1980) * s 5 * s 0 + ((-1980) * s 5 * s 1 + ((-2310) * s 5 * s 2 + ((-2310) * s 5 * s 3 + ((-2310) * s 5 * s 4 + ((3114) * s 5 * s 5 + ((-1260) * s 5 * s 6 + ((-1260) * s 5 * s 7 + 0)))))))) + (((-1980) * s 6 * s 0 + ((-1980) * s 6 * s 1 + ((-2310) * s 6 * s 2 + ((-2310) * s 6 * s 3 + ((-2310) * s 6 * s 4 + ((-1260) * s 6 * s 5 + ((3114) * s 6 * s 6 + ((-1260) * s 6 * s 7 + 0)))))))) + (((-1980) * s 7 * s 0 + ((-1980) * s 7 * s 1 + ((-2310) * s 7 * s 2 + ((-2310) * s 7 * s 3 + ((-2310) * s 7 * s 4 + ((-1260) * s 7 * s 5 + ((-1260) * s 7 * s 6 + ((3114) * s 7 * s 7 + 0)))))))) + 0)))))))) = editedPoly23 s
  unfold editedPoly23
  ring

def editedS23 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 2) (x4 : Fin 2) (x5 : Fin 7) (x6 : Fin 7) (x7 : Fin 7) : Fin 8 → ℤ := ![2*(x0.val : ℤ)-1, 2*(x1.val : ℤ)-1, 2*(x2.val : ℤ)-1, 2*(x3.val : ℤ)-1, 2*(x4.val : ℤ)-1, 2*(x5.val : ℤ)-6, 2*(x6.val : ℤ)-6, 2*(x7.val : ℤ)-6]
def editedProfile23 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 2) (x4 : Fin 2) (x5 : Fin 7) (x6 : Fin 7) (x7 : Fin 7) : Prop := editedPoly23 (editedS23 x0 x1 x2 x3 x4 x5 x6 x7) = 144342

set_option maxRecDepth 8192 in
set_option maxHeartbeats 60000000 in
theorem editedProfile23_modular (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) : ∀ (x3 : Fin 2) (x4 : Fin 2) (x5 : Fin 7) (x6 : Fin 7) (x7 : Fin 7),
    editedProfile23 x0 x1 x2 x3 x4 x5 x6 x7 → ((2) * ((editedS23 x0 x1 x2 x3 x4 x5 x6 x7) 0 * (editedS23 x0 x1 x2 x3 x4 x5 x6 x7) 0) + (1) * ((editedS23 x0 x1 x2 x3 x4 x5 x6 x7) 0 * (editedS23 x0 x1 x2 x3 x4 x5 x6 x7) 1)) % 3 = 0 := by
  unfold editedProfile23
  fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem editedInverse23 : editedGram23 * groupedInverse editedLabel23 editedCoeff23 48114 =
    (962280 : ℤ) • (1 : ZMatrix 23) := by
  have h : ∀ i j : Fin 23, (editedGram23 * groupedInverse editedLabel23 editedCoeff23 48114) i j =
      ((962280 : ℤ) • (1 : ZMatrix 23)) i j := by
    intro i
    fin_cases i <;> decide +kernel
  ext i j
  exact h i j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem no_editedGram23 {A : ZMatrix 23} (hA : IsSign A) (hd : A.det ≠ 0)
    (hG : gram A = editedGram23) : False := by
  have h0 (j : Fin 23) := label_sum_domain (k := 1) editedLabel23 0 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h1 (j : Fin 23) := label_sum_domain (k := 1) editedLabel23 1 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h2 (j : Fin 23) := label_sum_domain (k := 1) editedLabel23 2 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h3 (j : Fin 23) := label_sum_domain (k := 1) editedLabel23 3 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h4 (j : Fin 23) := label_sum_domain (k := 1) editedLabel23 4 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h5 (j : Fin 23) := label_sum_domain (k := 6) editedLabel23 5 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h6 (j : Fin 23) := label_sum_domain (k := 6) editedLabel23 6 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h7 (j : Fin 23) := label_sum_domain (k := 6) editedLabel23 7 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  let x0 : Fin 23 → Fin 2 := fun j => Classical.choose (h0 j)
  let x1 : Fin 23 → Fin 2 := fun j => Classical.choose (h1 j)
  let x2 : Fin 23 → Fin 2 := fun j => Classical.choose (h2 j)
  let x3 : Fin 23 → Fin 2 := fun j => Classical.choose (h3 j)
  let x4 : Fin 23 → Fin 2 := fun j => Classical.choose (h4 j)
  let x5 : Fin 23 → Fin 7 := fun j => Classical.choose (h5 j)
  let x6 : Fin 23 → Fin 7 := fun j => Classical.choose (h6 j)
  let x7 : Fin 23 → Fin 7 := fun j => Classical.choose (h7 j)
  have hx0 (j : Fin 23) : labelSum editedLabel23 (fun i => A i j) 0 = 2*((x0 j).val : ℤ)-1 := Classical.choose_spec (h0 j)
  have hx1 (j : Fin 23) : labelSum editedLabel23 (fun i => A i j) 1 = 2*((x1 j).val : ℤ)-1 := Classical.choose_spec (h1 j)
  have hx2 (j : Fin 23) : labelSum editedLabel23 (fun i => A i j) 2 = 2*((x2 j).val : ℤ)-1 := Classical.choose_spec (h2 j)
  have hx3 (j : Fin 23) : labelSum editedLabel23 (fun i => A i j) 3 = 2*((x3 j).val : ℤ)-1 := Classical.choose_spec (h3 j)
  have hx4 (j : Fin 23) : labelSum editedLabel23 (fun i => A i j) 4 = 2*((x4 j).val : ℤ)-1 := Classical.choose_spec (h4 j)
  have hx5 (j : Fin 23) : labelSum editedLabel23 (fun i => A i j) 5 = 2*((x5 j).val : ℤ)-6 := Classical.choose_spec (h5 j)
  have hx6 (j : Fin 23) : labelSum editedLabel23 (fun i => A i j) 6 = 2*((x6 j).val : ℤ)-6 := Classical.choose_spec (h6 j)
  have hx7 (j : Fin 23) : labelSum editedLabel23 (fun i => A i j) 7 = 2*((x7 j).val : ℤ)-6 := Classical.choose_spec (h7 j)
  have hp (j : Fin 23) : editedProfile23 (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (x7 j) := by
    have he := grouped_profile_equation A editedLabel23 editedCoeff23 48114 hA hd (by rw [hG]; exact editedInverse23) j
    rw [editedQuad23_expansion] at he
    unfold editedPoly23 at he
    rw [hx0 j, hx1 j, hx2 j, hx3 j, hx4 j, hx5 j, hx6 j, hx7 j] at he
    exact he
  have hm0 := label_sum_moment A editedLabel23 0 0
  rw [hG] at hm0
  have hv0 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel23 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel23 k = 0), editedGram23 i k) = (23 : ℤ) := by decide +kernel
  rw [hv0] at hm0
  have hm1 := label_sum_moment A editedLabel23 0 1
  rw [hG] at hm1
  have hv1 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel23 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel23 k = 1), editedGram23 i k) = (3 : ℤ) := by decide +kernel
  rw [hv1] at hm1
  let f : Fin 23 → Fin 2 → ℤ := fun j => ![labelSum editedLabel23 (fun i => A i j) 0 * labelSum editedLabel23 (fun i => A i j) 0, labelSum editedLabel23 (fun i => A i j) 0 * labelSum editedLabel23 (fun i => A i j) 1]
  have hm : ∀ i : Fin 2, (∑ j, f j i) = (![23, 3] : Fin 2 → ℤ) i := by
    intro i
    fin_cases i
    · exact hm0
    · exact hm1
  apply modular_moment_obstruction (![2, 1] : Fin 2 → ℤ) (![23, 3] : Fin 2 → ℤ) f hm
  · intro j
    have h := editedProfile23_modular (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (x7 j) (hp j)
    have hs : (∑ i : Fin 2, (![2, 1] : Fin 2 → ℤ) i * f j i) =
        (2) * (labelSum editedLabel23 (fun i => A i j) 0 * labelSum editedLabel23 (fun i => A i j) 0) + (1) * (labelSum editedLabel23 (fun i => A i j) 0 * labelSum editedLabel23 (fun i => A i j) 1) := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
      change ((2) * (labelSum editedLabel23 (fun i => A i j) 0 * labelSum editedLabel23 (fun i => A i j) 0) + ((1) * (labelSum editedLabel23 (fun i => A i j) 0 * labelSum editedLabel23 (fun i => A i j) 1) + 0)) = _
      ring
    rw [hs, hx0 j, hx1 j]
    exact h
  · norm_num [Fin.sum_univ_succ]

end Hadamard
