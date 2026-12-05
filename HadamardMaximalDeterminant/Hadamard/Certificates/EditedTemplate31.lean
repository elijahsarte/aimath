module

public import Hadamard.Bounds.GroupedInverse
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- R16 representative 31: [1, 1, 2, 2, 2, 2, 4, 9], edited block pair [0, 2].
def editedLabel31 : Fin 23 → Fin 9 := ![0, 2, 1, 3, 4, 4, 5, 5, 6, 6, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8]
def editedCoeff31 : ZMatrix 9 := !![-196, 69090, -18375, -29890, -15750, -15750, -15750, -12250, -7875; 69090, 294, -13230, 27930, -11340, -11340, -11340, -8820, -5670; -18375, -13230, 18424, -20580, -19530, -19530, -19530, -15190, -9765; -29890, 27930, -20580, 15974, -17640, -17640, -17640, -13720, -8820; -15750, -11340, -19530, -17640, 18582, -16740, -16740, -13020, -8370; -15750, -11340, -19530, -17640, -16740, 18582, -16740, -13020, -8370; -15750, -11340, -19530, -17640, -16740, -16740, 18582, -13020, -8370; -12250, -8820, -15190, -13720, -13020, -13020, -13020, 17346, -6510; -7875, -5670, -9765, -8820, -8370, -8370, -8370, -6510, 13476]
def editedBlock31 : ZMatrix 9 := !![3, 7, -1, -1, -1, -1, -1, -1, -1; 7, 3, -1, 3, -1, -1, -1, -1, -1; -1, -1, 3, -1, -1, -1, -1, -1, -1; -1, 3, -1, 3, -1, -1, -1, -1, -1; -1, -1, -1, -1, 3, -1, -1, -1, -1; -1, -1, -1, -1, -1, 3, -1, -1, -1; -1, -1, -1, -1, -1, -1, 3, -1, -1; -1, -1, -1, -1, -1, -1, -1, 3, -1; -1, -1, -1, -1, -1, -1, -1, -1, 3]
def editedGram31 : ZMatrix 23 := Matrix.of fun i j =>
  if i = j then 23 else editedBlock31 (editedLabel31 i) (editedLabel31 j)

def editedPoly31 (s : Fin 9 → ℤ) : ℤ := (-196) * s 0 * s 0 + (138180) * s 0 * s 1 + (-36750) * s 0 * s 2 + (-59780) * s 0 * s 3 + (-31500) * s 0 * s 4 + (-31500) * s 0 * s 5 + (-31500) * s 0 * s 6 + (-24500) * s 0 * s 7 + (-15750) * s 0 * s 8 + (294) * s 1 * s 1 + (-26460) * s 1 * s 2 + (55860) * s 1 * s 3 + (-22680) * s 1 * s 4 + (-22680) * s 1 * s 5 + (-22680) * s 1 * s 6 + (-17640) * s 1 * s 7 + (-11340) * s 1 * s 8 + (18424) * s 2 * s 2 + (-41160) * s 2 * s 3 + (-39060) * s 2 * s 4 + (-39060) * s 2 * s 5 + (-39060) * s 2 * s 6 + (-30380) * s 2 * s 7 + (-19530) * s 2 * s 8 + (15974) * s 3 * s 3 + (-35280) * s 3 * s 4 + (-35280) * s 3 * s 5 + (-35280) * s 3 * s 6 + (-27440) * s 3 * s 7 + (-17640) * s 3 * s 8 + (18582) * s 4 * s 4 + (-33480) * s 4 * s 5 + (-33480) * s 4 * s 6 + (-26040) * s 4 * s 7 + (-16740) * s 4 * s 8 + (18582) * s 5 * s 5 + (-33480) * s 5 * s 6 + (-26040) * s 5 * s 7 + (-16740) * s 5 * s 8 + (18582) * s 6 * s 6 + (-26040) * s 6 * s 7 + (-16740) * s 6 * s 8 + (17346) * s 7 * s 7 + (-13020) * s 7 * s 8 + (13476) * s 8 * s 8

theorem editedQuad31_expansion (s : Fin 9 → ℤ) : groupedQuad editedCoeff31 s = editedPoly31 s := by
  simp only [groupedQuad, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change (((-196) * s 0 * s 0 + ((69090) * s 0 * s 1 + ((-18375) * s 0 * s 2 + ((-29890) * s 0 * s 3 + ((-15750) * s 0 * s 4 + ((-15750) * s 0 * s 5 + ((-15750) * s 0 * s 6 + ((-12250) * s 0 * s 7 + ((-7875) * s 0 * s 8 + 0))))))))) + (((69090) * s 1 * s 0 + ((294) * s 1 * s 1 + ((-13230) * s 1 * s 2 + ((27930) * s 1 * s 3 + ((-11340) * s 1 * s 4 + ((-11340) * s 1 * s 5 + ((-11340) * s 1 * s 6 + ((-8820) * s 1 * s 7 + ((-5670) * s 1 * s 8 + 0))))))))) + (((-18375) * s 2 * s 0 + ((-13230) * s 2 * s 1 + ((18424) * s 2 * s 2 + ((-20580) * s 2 * s 3 + ((-19530) * s 2 * s 4 + ((-19530) * s 2 * s 5 + ((-19530) * s 2 * s 6 + ((-15190) * s 2 * s 7 + ((-9765) * s 2 * s 8 + 0))))))))) + (((-29890) * s 3 * s 0 + ((27930) * s 3 * s 1 + ((-20580) * s 3 * s 2 + ((15974) * s 3 * s 3 + ((-17640) * s 3 * s 4 + ((-17640) * s 3 * s 5 + ((-17640) * s 3 * s 6 + ((-13720) * s 3 * s 7 + ((-8820) * s 3 * s 8 + 0))))))))) + (((-15750) * s 4 * s 0 + ((-11340) * s 4 * s 1 + ((-19530) * s 4 * s 2 + ((-17640) * s 4 * s 3 + ((18582) * s 4 * s 4 + ((-16740) * s 4 * s 5 + ((-16740) * s 4 * s 6 + ((-13020) * s 4 * s 7 + ((-8370) * s 4 * s 8 + 0))))))))) + (((-15750) * s 5 * s 0 + ((-11340) * s 5 * s 1 + ((-19530) * s 5 * s 2 + ((-17640) * s 5 * s 3 + ((-16740) * s 5 * s 4 + ((18582) * s 5 * s 5 + ((-16740) * s 5 * s 6 + ((-13020) * s 5 * s 7 + ((-8370) * s 5 * s 8 + 0))))))))) + (((-15750) * s 6 * s 0 + ((-11340) * s 6 * s 1 + ((-19530) * s 6 * s 2 + ((-17640) * s 6 * s 3 + ((-16740) * s 6 * s 4 + ((-16740) * s 6 * s 5 + ((18582) * s 6 * s 6 + ((-13020) * s 6 * s 7 + ((-8370) * s 6 * s 8 + 0))))))))) + (((-12250) * s 7 * s 0 + ((-8820) * s 7 * s 1 + ((-15190) * s 7 * s 2 + ((-13720) * s 7 * s 3 + ((-13020) * s 7 * s 4 + ((-13020) * s 7 * s 5 + ((-13020) * s 7 * s 6 + ((17346) * s 7 * s 7 + ((-6510) * s 7 * s 8 + 0))))))))) + (((-7875) * s 8 * s 0 + ((-5670) * s 8 * s 1 + ((-9765) * s 8 * s 2 + ((-8820) * s 8 * s 3 + ((-8370) * s 8 * s 4 + ((-8370) * s 8 * s 5 + ((-8370) * s 8 * s 6 + ((-6510) * s 8 * s 7 + ((13476) * s 8 * s 8 + 0))))))))) + 0))))))))) = editedPoly31 s
  unfold editedPoly31
  ring

def editedS31 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 2) (x4 : Fin 3) (x5 : Fin 3) (x6 : Fin 3) (x7 : Fin 5) (x8 : Fin 10) : Fin 9 → ℤ := ![2*(x0.val : ℤ)-1, 2*(x1.val : ℤ)-1, 2*(x2.val : ℤ)-1, 2*(x3.val : ℤ)-1, 2*(x4.val : ℤ)-2, 2*(x5.val : ℤ)-2, 2*(x6.val : ℤ)-2, 2*(x7.val : ℤ)-4, 2*(x8.val : ℤ)-9]
def editedProfile31 (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) (x3 : Fin 2) (x4 : Fin 3) (x5 : Fin 3) (x6 : Fin 3) (x7 : Fin 5) (x8 : Fin 10) : Prop := editedPoly31 (editedS31 x0 x1 x2 x3 x4 x5 x6 x7 x8) = 741762

set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem editedProfile31_modular (x0 : Fin 2) (x1 : Fin 2) (x2 : Fin 2) : ∀ (x3 : Fin 2) (x4 : Fin 3) (x5 : Fin 3) (x6 : Fin 3) (x7 : Fin 5) (x8 : Fin 10),
    editedProfile31 x0 x1 x2 x3 x4 x5 x6 x7 x8 → ((1) * ((editedS31 x0 x1 x2 x3 x4 x5 x6 x7 x8) 0 * (editedS31 x0 x1 x2 x3 x4 x5 x6 x7 x8) 0)) % 3 = 0 := by
  unfold editedProfile31
  fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem editedInverse31 : editedGram31 * groupedInverse editedLabel31 editedCoeff31 247254 =
    (4945080 : ℤ) • (1 : ZMatrix 23) := by
  have h : ∀ i j : Fin 23, (editedGram31 * groupedInverse editedLabel31 editedCoeff31 247254) i j =
      ((4945080 : ℤ) • (1 : ZMatrix 23)) i j := by
    intro i
    fin_cases i <;> decide +kernel
  ext i j
  exact h i j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
theorem no_editedGram31 {A : ZMatrix 23} (hA : IsSign A) (hd : A.det ≠ 0)
    (hG : gram A = editedGram31) : False := by
  have h0 (j : Fin 23) := label_sum_domain (k := 1) editedLabel31 0 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h1 (j : Fin 23) := label_sum_domain (k := 1) editedLabel31 1 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h2 (j : Fin 23) := label_sum_domain (k := 1) editedLabel31 2 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h3 (j : Fin 23) := label_sum_domain (k := 1) editedLabel31 3 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h4 (j : Fin 23) := label_sum_domain (k := 2) editedLabel31 4 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h5 (j : Fin 23) := label_sum_domain (k := 2) editedLabel31 5 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h6 (j : Fin 23) := label_sum_domain (k := 2) editedLabel31 6 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h7 (j : Fin 23) := label_sum_domain (k := 4) editedLabel31 7 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h8 (j : Fin 23) := label_sum_domain (k := 9) editedLabel31 8 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  let x0 : Fin 23 → Fin 2 := fun j => Classical.choose (h0 j)
  let x1 : Fin 23 → Fin 2 := fun j => Classical.choose (h1 j)
  let x2 : Fin 23 → Fin 2 := fun j => Classical.choose (h2 j)
  let x3 : Fin 23 → Fin 2 := fun j => Classical.choose (h3 j)
  let x4 : Fin 23 → Fin 3 := fun j => Classical.choose (h4 j)
  let x5 : Fin 23 → Fin 3 := fun j => Classical.choose (h5 j)
  let x6 : Fin 23 → Fin 3 := fun j => Classical.choose (h6 j)
  let x7 : Fin 23 → Fin 5 := fun j => Classical.choose (h7 j)
  let x8 : Fin 23 → Fin 10 := fun j => Classical.choose (h8 j)
  have hx0 (j : Fin 23) : labelSum editedLabel31 (fun i => A i j) 0 = 2*((x0 j).val : ℤ)-1 := Classical.choose_spec (h0 j)
  have hx1 (j : Fin 23) : labelSum editedLabel31 (fun i => A i j) 1 = 2*((x1 j).val : ℤ)-1 := Classical.choose_spec (h1 j)
  have hx2 (j : Fin 23) : labelSum editedLabel31 (fun i => A i j) 2 = 2*((x2 j).val : ℤ)-1 := Classical.choose_spec (h2 j)
  have hx3 (j : Fin 23) : labelSum editedLabel31 (fun i => A i j) 3 = 2*((x3 j).val : ℤ)-1 := Classical.choose_spec (h3 j)
  have hx4 (j : Fin 23) : labelSum editedLabel31 (fun i => A i j) 4 = 2*((x4 j).val : ℤ)-2 := Classical.choose_spec (h4 j)
  have hx5 (j : Fin 23) : labelSum editedLabel31 (fun i => A i j) 5 = 2*((x5 j).val : ℤ)-2 := Classical.choose_spec (h5 j)
  have hx6 (j : Fin 23) : labelSum editedLabel31 (fun i => A i j) 6 = 2*((x6 j).val : ℤ)-2 := Classical.choose_spec (h6 j)
  have hx7 (j : Fin 23) : labelSum editedLabel31 (fun i => A i j) 7 = 2*((x7 j).val : ℤ)-4 := Classical.choose_spec (h7 j)
  have hx8 (j : Fin 23) : labelSum editedLabel31 (fun i => A i j) 8 = 2*((x8 j).val : ℤ)-9 := Classical.choose_spec (h8 j)
  have hp (j : Fin 23) : editedProfile31 (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (x7 j) (x8 j) := by
    have he := grouped_profile_equation A editedLabel31 editedCoeff31 247254 hA hd (by rw [hG]; exact editedInverse31) j
    rw [editedQuad31_expansion] at he
    unfold editedPoly31 at he
    rw [hx0 j, hx1 j, hx2 j, hx3 j, hx4 j, hx5 j, hx6 j, hx7 j, hx8 j] at he
    exact he
  have hm0 := label_sum_moment A editedLabel31 0 0
  rw [hG] at hm0
  have hv0 : (∑ i ∈ Finset.univ.filter (fun i => editedLabel31 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => editedLabel31 k = 0), editedGram31 i k) = (23 : ℤ) := by decide +kernel
  rw [hv0] at hm0
  let f : Fin 23 → Fin 1 → ℤ := fun j => ![labelSum editedLabel31 (fun i => A i j) 0 * labelSum editedLabel31 (fun i => A i j) 0]
  have hm : ∀ i : Fin 1, (∑ j, f j i) = (![23] : Fin 1 → ℤ) i := by
    intro i
    fin_cases i
    · exact hm0
  apply modular_moment_obstruction (![1] : Fin 1 → ℤ) (![23] : Fin 1 → ℤ) f hm
  · intro j
    have h := editedProfile31_modular (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (x7 j) (x8 j) (hp j)
    have hs : (∑ i : Fin 1, (![1] : Fin 1 → ℤ) i * f j i) =
        (1) * (labelSum editedLabel31 (fun i => A i j) 0 * labelSum editedLabel31 (fun i => A i j) 0) := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
      change ((1) * (labelSum editedLabel31 (fun i => A i j) 0 * labelSum editedLabel31 (fun i => A i j) 0) + 0) = _
      ring
    rw [hs, hx0 j]
    exact h
  · norm_num [Fin.sum_univ_succ]

end Hadamard
