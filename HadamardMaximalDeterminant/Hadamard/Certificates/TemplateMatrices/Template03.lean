module

public import Hadamard.Bounds.TemplateBridge
public import Hadamard.Certificates.TemplateProfiles.Profile03
@[expose] public section

namespace Hadamard
open scoped BigOperators

def labelR11_03 : Fin 23 → Fin 8 := ![0, 1, 2, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7]
def coeffR11_03 : Fin 8 → ℤ := ![15, 15, 15, 15, 10, 9, 9, 9]
def gramR11_03 : ZMatrix 23 := Matrix.of fun i j =>
  if i = j then 23 else if labelR11_03 i = labelR11_03 j then 3 else -1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem inverseR11_03 : gramR11_03 * labelInverse labelR11_03 coeffR11_03 360 125 =
    (20*360*125 : ℤ) • (1 : ZMatrix 23) := by
  have h : ∀ i j : Fin 23, (gramR11_03 * labelInverse labelR11_03 coeffR11_03 360 125) i j =
      ((20*360*125 : ℤ) • (1 : ZMatrix 23)) i j := by
    intro i
    fin_cases i <;> decide +kernel
  ext i j
  exact h i j

-- Full matrix exclusion, using the R09 scalar certificate and R10 bridge.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem no_gramR11_03 {A : ZMatrix 23} (hA : IsSign A) (hd : A.det ≠ 0)
    (hG : gram A = gramR11_03) : False := by
  have h0 (j : Fin 23) := label_sum_domain (k := 1) labelR11_03 0 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h1 (j : Fin 23) := label_sum_domain (k := 1) labelR11_03 1 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h2 (j : Fin 23) := label_sum_domain (k := 1) labelR11_03 2 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h3 (j : Fin 23) := label_sum_domain (k := 1) labelR11_03 3 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h4 (j : Fin 23) := label_sum_domain (k := 4) labelR11_03 4 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h5 (j : Fin 23) := label_sum_domain (k := 5) labelR11_03 5 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h6 (j : Fin 23) := label_sum_domain (k := 5) labelR11_03 6 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h7 (j : Fin 23) := label_sum_domain (k := 5) labelR11_03 7 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  let x0 : Fin 23 → Fin 2 := fun j => Classical.choose (h0 j)
  let x1 : Fin 23 → Fin 2 := fun j => Classical.choose (h1 j)
  let x2 : Fin 23 → Fin 2 := fun j => Classical.choose (h2 j)
  let x3 : Fin 23 → Fin 2 := fun j => Classical.choose (h3 j)
  let x4 : Fin 23 → Fin 5 := fun j => Classical.choose (h4 j)
  let x5 : Fin 23 → Fin 6 := fun j => Classical.choose (h5 j)
  let x6 : Fin 23 → Fin 6 := fun j => Classical.choose (h6 j)
  let x7 : Fin 23 → Fin 6 := fun j => Classical.choose (h7 j)
  have hx0 (j : Fin 23) : labelSum labelR11_03 (fun i => A i j) 0 = 2*((x0 j).val : ℤ)-1 := Classical.choose_spec (h0 j)
  have hx1 (j : Fin 23) : labelSum labelR11_03 (fun i => A i j) 1 = 2*((x1 j).val : ℤ)-1 := Classical.choose_spec (h1 j)
  have hx2 (j : Fin 23) : labelSum labelR11_03 (fun i => A i j) 2 = 2*((x2 j).val : ℤ)-1 := Classical.choose_spec (h2 j)
  have hx3 (j : Fin 23) : labelSum labelR11_03 (fun i => A i j) 3 = 2*((x3 j).val : ℤ)-1 := Classical.choose_spec (h3 j)
  have hx4 (j : Fin 23) : labelSum labelR11_03 (fun i => A i j) 4 = 2*((x4 j).val : ℤ)-4 := Classical.choose_spec (h4 j)
  have hx5 (j : Fin 23) : labelSum labelR11_03 (fun i => A i j) 5 = 2*((x5 j).val : ℤ)-5 := Classical.choose_spec (h5 j)
  have hx6 (j : Fin 23) : labelSum labelR11_03 (fun i => A i j) 6 = 2*((x6 j).val : ℤ)-5 := Classical.choose_spec (h6 j)
  have hx7 (j : Fin 23) : labelSum labelR11_03 (fun i => A i j) 7 = 2*((x7 j).val : ℤ)-5 := Classical.choose_spec (h7 j)
  have hp (j : Fin 23) : profileR09_03 (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (x7 j) := by
    have he := label_profile_equation A labelR11_03 coeffR11_03 360 125 hA hd (by rw [hG]; exact inverseR11_03) j
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at he
    change 3*360*125 - 4*125*(15*(labelSum labelR11_03 (fun i => A i j) 0)^2 + (15*(labelSum labelR11_03 (fun i => A i j) 1)^2 + (15*(labelSum labelR11_03 (fun i => A i j) 2)^2 + (15*(labelSum labelR11_03 (fun i => A i j) 3)^2 + (10*(labelSum labelR11_03 (fun i => A i j) 4)^2 + (9*(labelSum labelR11_03 (fun i => A i j) 5)^2 + (9*(labelSum labelR11_03 (fun i => A i j) 6)^2 + (9*(labelSum labelR11_03 (fun i => A i j) 7)^2 + 0)))))))) + 20*(15*labelSum labelR11_03 (fun i => A i j) 0 + (15*labelSum labelR11_03 (fun i => A i j) 1 + (15*labelSum labelR11_03 (fun i => A i j) 2 + (15*labelSum labelR11_03 (fun i => A i j) 3 + (10*labelSum labelR11_03 (fun i => A i j) 4 + (9*labelSum labelR11_03 (fun i => A i j) 5 + (9*labelSum labelR11_03 (fun i => A i j) 6 + (9*labelSum labelR11_03 (fun i => A i j) 7 + 0))))))))^2 = 0 at he
    rw [hx0 j, hx1 j, hx2 j, hx3 j, hx4 j, hx5 j, hx6 j, hx7 j] at he
    unfold profileR09_03
    nlinarith only [he]
  apply profileR09_03_no_moments x0 x1 x2 x3 x4 x5 x6 x7 hp
  · have hm := label_sum_moment A labelR11_03 0 3
    rw [hG] at hm
    have hv : (∑ i ∈ Finset.univ.filter (fun i => labelR11_03 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => labelR11_03 k = 3), gramR11_03 i k) = (-1 : ℤ) := by decide +kernel
    rw [hv] at hm
    simpa only [hx0, hx3] using hm
  · have hm := label_sum_moment A labelR11_03 0 5
    rw [hG] at hm
    have hv : (∑ i ∈ Finset.univ.filter (fun i => labelR11_03 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => labelR11_03 k = 5), gramR11_03 i k) = (-5 : ℤ) := by decide +kernel
    rw [hv] at hm
    simpa only [hx0, hx5] using hm
  · have hm := label_sum_moment A labelR11_03 0 6
    rw [hG] at hm
    have hv : (∑ i ∈ Finset.univ.filter (fun i => labelR11_03 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => labelR11_03 k = 6), gramR11_03 i k) = (-5 : ℤ) := by decide +kernel
    rw [hv] at hm
    simpa only [hx0, hx6] using hm
  · have hm := label_sum_moment A labelR11_03 0 7
    rw [hG] at hm
    have hv : (∑ i ∈ Finset.univ.filter (fun i => labelR11_03 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => labelR11_03 k = 7), gramR11_03 i k) = (-5 : ℤ) := by decide +kernel
    rw [hv] at hm
    simpa only [hx0, hx7] using hm
  · have hm := label_sum_moment A labelR11_03 1 2
    rw [hG] at hm
    have hv : (∑ i ∈ Finset.univ.filter (fun i => labelR11_03 i = 1),
      ∑ k ∈ Finset.univ.filter (fun k => labelR11_03 k = 2), gramR11_03 i k) = (-1 : ℤ) := by decide +kernel
    rw [hv] at hm
    simpa only [hx1, hx2] using hm
  · have hm := label_sum_moment A labelR11_03 1 5
    rw [hG] at hm
    have hv : (∑ i ∈ Finset.univ.filter (fun i => labelR11_03 i = 1),
      ∑ k ∈ Finset.univ.filter (fun k => labelR11_03 k = 5), gramR11_03 i k) = (-5 : ℤ) := by decide +kernel
    rw [hv] at hm
    simpa only [hx1, hx5] using hm
  · have hm := label_sum_moment A labelR11_03 1 6
    rw [hG] at hm
    have hv : (∑ i ∈ Finset.univ.filter (fun i => labelR11_03 i = 1),
      ∑ k ∈ Finset.univ.filter (fun k => labelR11_03 k = 6), gramR11_03 i k) = (-5 : ℤ) := by decide +kernel
    rw [hv] at hm
    simpa only [hx1, hx6] using hm
  · have hm := label_sum_moment A labelR11_03 1 7
    rw [hG] at hm
    have hv : (∑ i ∈ Finset.univ.filter (fun i => labelR11_03 i = 1),
      ∑ k ∈ Finset.univ.filter (fun k => labelR11_03 k = 7), gramR11_03 i k) = (-5 : ℤ) := by decide +kernel
    rw [hv] at hm
    simpa only [hx1, hx7] using hm
  · have hm := label_sum_moment A labelR11_03 2 5
    rw [hG] at hm
    have hv : (∑ i ∈ Finset.univ.filter (fun i => labelR11_03 i = 2),
      ∑ k ∈ Finset.univ.filter (fun k => labelR11_03 k = 5), gramR11_03 i k) = (-5 : ℤ) := by decide +kernel
    rw [hv] at hm
    simpa only [hx2, hx5] using hm
  · have hm := label_sum_moment A labelR11_03 2 6
    rw [hG] at hm
    have hv : (∑ i ∈ Finset.univ.filter (fun i => labelR11_03 i = 2),
      ∑ k ∈ Finset.univ.filter (fun k => labelR11_03 k = 6), gramR11_03 i k) = (-5 : ℤ) := by decide +kernel
    rw [hv] at hm
    simpa only [hx2, hx6] using hm
  · have hm := label_sum_moment A labelR11_03 2 7
    rw [hG] at hm
    have hv : (∑ i ∈ Finset.univ.filter (fun i => labelR11_03 i = 2),
      ∑ k ∈ Finset.univ.filter (fun k => labelR11_03 k = 7), gramR11_03 i k) = (-5 : ℤ) := by decide +kernel
    rw [hv] at hm
    simpa only [hx2, hx7] using hm
  · have hm := label_sum_moment A labelR11_03 3 5
    rw [hG] at hm
    have hv : (∑ i ∈ Finset.univ.filter (fun i => labelR11_03 i = 3),
      ∑ k ∈ Finset.univ.filter (fun k => labelR11_03 k = 5), gramR11_03 i k) = (-5 : ℤ) := by decide +kernel
    rw [hv] at hm
    simpa only [hx3, hx5] using hm
  · have hm := label_sum_moment A labelR11_03 3 6
    rw [hG] at hm
    have hv : (∑ i ∈ Finset.univ.filter (fun i => labelR11_03 i = 3),
      ∑ k ∈ Finset.univ.filter (fun k => labelR11_03 k = 6), gramR11_03 i k) = (-5 : ℤ) := by decide +kernel
    rw [hv] at hm
    simpa only [hx3, hx6] using hm
  · have hm := label_sum_moment A labelR11_03 3 7
    rw [hG] at hm
    have hv : (∑ i ∈ Finset.univ.filter (fun i => labelR11_03 i = 3),
      ∑ k ∈ Finset.univ.filter (fun k => labelR11_03 k = 7), gramR11_03 i k) = (-5 : ℤ) := by decide +kernel
    rw [hv] at hm
    simpa only [hx3, hx7] using hm
  · have hm := label_sum_moment A labelR11_03 5 5
    rw [hG] at hm
    have hv : (∑ i ∈ Finset.univ.filter (fun i => labelR11_03 i = 5),
      ∑ k ∈ Finset.univ.filter (fun k => labelR11_03 k = 5), gramR11_03 i k) = (175 : ℤ) := by decide +kernel
    rw [hv] at hm
    simpa only [hx5, pow_two] using hm
  · have hm := label_sum_moment A labelR11_03 6 6
    rw [hG] at hm
    have hv : (∑ i ∈ Finset.univ.filter (fun i => labelR11_03 i = 6),
      ∑ k ∈ Finset.univ.filter (fun k => labelR11_03 k = 6), gramR11_03 i k) = (175 : ℤ) := by decide +kernel
    rw [hv] at hm
    simpa only [hx6, pow_two] using hm
  · have hm := label_sum_moment A labelR11_03 7 7
    rw [hG] at hm
    have hv : (∑ i ∈ Finset.univ.filter (fun i => labelR11_03 i = 7),
      ∑ k ∈ Finset.univ.filter (fun k => labelR11_03 k = 7), gramR11_03 i k) = (175 : ℤ) := by decide +kernel
    rw [hv] at hm
    simpa only [hx7, pow_two] using hm

end Hadamard
