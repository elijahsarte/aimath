module

public import Hadamard.Bounds.TemplateBridge
public import Hadamard.Certificates.TemplateProfiles.Profile02
@[expose] public section

namespace Hadamard
open scoped BigOperators

def labelR11_02 : Fin 23 → Fin 9 := ![0, 1, 2, 3, 4, 4, 5, 5, 6, 6, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8]
def coeffR11_02 : Fin 9 → ℤ := ![21, 21, 21, 21, 18, 18, 18, 14, 9]
def gramR11_02 : ZMatrix 23 := Matrix.of fun i j =>
  if i = j then 23 else if labelR11_02 i = labelR11_02 j then 3 else -1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem inverseR11_02 : gramR11_02 * labelInverse labelR11_02 coeffR11_02 504 175 =
    (20*504*175 : ℤ) • (1 : ZMatrix 23) := by
  have h : ∀ i j : Fin 23, (gramR11_02 * labelInverse labelR11_02 coeffR11_02 504 175) i j =
      ((20*504*175 : ℤ) • (1 : ZMatrix 23)) i j := by
    intro i
    fin_cases i <;> decide +kernel
  ext i j
  exact h i j

-- Full matrix exclusion, using the R09 scalar certificate and R10 bridge.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem no_gramR11_02 {A : ZMatrix 23} (hA : IsSign A) (hd : A.det ≠ 0)
    (hG : gram A = gramR11_02) : False := by
  have h0 (j : Fin 23) := label_sum_domain (k := 1) labelR11_02 0 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h1 (j : Fin 23) := label_sum_domain (k := 1) labelR11_02 1 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h2 (j : Fin 23) := label_sum_domain (k := 1) labelR11_02 2 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h3 (j : Fin 23) := label_sum_domain (k := 1) labelR11_02 3 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h4 (j : Fin 23) := label_sum_domain (k := 2) labelR11_02 4 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h5 (j : Fin 23) := label_sum_domain (k := 2) labelR11_02 5 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h6 (j : Fin 23) := label_sum_domain (k := 2) labelR11_02 6 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h7 (j : Fin 23) := label_sum_domain (k := 4) labelR11_02 7 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h8 (j : Fin 23) := label_sum_domain (k := 9) labelR11_02 8 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  let x0 : Fin 23 → Fin 2 := fun j => Classical.choose (h0 j)
  let x1 : Fin 23 → Fin 2 := fun j => Classical.choose (h1 j)
  let x2 : Fin 23 → Fin 2 := fun j => Classical.choose (h2 j)
  let x3 : Fin 23 → Fin 2 := fun j => Classical.choose (h3 j)
  let x4 : Fin 23 → Fin 3 := fun j => Classical.choose (h4 j)
  let x5 : Fin 23 → Fin 3 := fun j => Classical.choose (h5 j)
  let x6 : Fin 23 → Fin 3 := fun j => Classical.choose (h6 j)
  let x7 : Fin 23 → Fin 5 := fun j => Classical.choose (h7 j)
  let x8 : Fin 23 → Fin 10 := fun j => Classical.choose (h8 j)
  have hx0 (j : Fin 23) : labelSum labelR11_02 (fun i => A i j) 0 = 2*((x0 j).val : ℤ)-1 := Classical.choose_spec (h0 j)
  have hx1 (j : Fin 23) : labelSum labelR11_02 (fun i => A i j) 1 = 2*((x1 j).val : ℤ)-1 := Classical.choose_spec (h1 j)
  have hx2 (j : Fin 23) : labelSum labelR11_02 (fun i => A i j) 2 = 2*((x2 j).val : ℤ)-1 := Classical.choose_spec (h2 j)
  have hx3 (j : Fin 23) : labelSum labelR11_02 (fun i => A i j) 3 = 2*((x3 j).val : ℤ)-1 := Classical.choose_spec (h3 j)
  have hx4 (j : Fin 23) : labelSum labelR11_02 (fun i => A i j) 4 = 2*((x4 j).val : ℤ)-2 := Classical.choose_spec (h4 j)
  have hx5 (j : Fin 23) : labelSum labelR11_02 (fun i => A i j) 5 = 2*((x5 j).val : ℤ)-2 := Classical.choose_spec (h5 j)
  have hx6 (j : Fin 23) : labelSum labelR11_02 (fun i => A i j) 6 = 2*((x6 j).val : ℤ)-2 := Classical.choose_spec (h6 j)
  have hx7 (j : Fin 23) : labelSum labelR11_02 (fun i => A i j) 7 = 2*((x7 j).val : ℤ)-4 := Classical.choose_spec (h7 j)
  have hx8 (j : Fin 23) : labelSum labelR11_02 (fun i => A i j) 8 = 2*((x8 j).val : ℤ)-9 := Classical.choose_spec (h8 j)
  have hp (j : Fin 23) : profileR09_02 (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (x7 j) (x8 j) := by
    have he := label_profile_equation A labelR11_02 coeffR11_02 504 175 hA hd (by rw [hG]; exact inverseR11_02) j
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at he
    change 3*504*175 - 4*175*(21*(labelSum labelR11_02 (fun i => A i j) 0)^2 + (21*(labelSum labelR11_02 (fun i => A i j) 1)^2 + (21*(labelSum labelR11_02 (fun i => A i j) 2)^2 + (21*(labelSum labelR11_02 (fun i => A i j) 3)^2 + (18*(labelSum labelR11_02 (fun i => A i j) 4)^2 + (18*(labelSum labelR11_02 (fun i => A i j) 5)^2 + (18*(labelSum labelR11_02 (fun i => A i j) 6)^2 + (14*(labelSum labelR11_02 (fun i => A i j) 7)^2 + (9*(labelSum labelR11_02 (fun i => A i j) 8)^2 + 0))))))))) + 20*(21*labelSum labelR11_02 (fun i => A i j) 0 + (21*labelSum labelR11_02 (fun i => A i j) 1 + (21*labelSum labelR11_02 (fun i => A i j) 2 + (21*labelSum labelR11_02 (fun i => A i j) 3 + (18*labelSum labelR11_02 (fun i => A i j) 4 + (18*labelSum labelR11_02 (fun i => A i j) 5 + (18*labelSum labelR11_02 (fun i => A i j) 6 + (14*labelSum labelR11_02 (fun i => A i j) 7 + (9*labelSum labelR11_02 (fun i => A i j) 8 + 0)))))))))^2 = 0 at he
    rw [hx0 j, hx1 j, hx2 j, hx3 j, hx4 j, hx5 j, hx6 j, hx7 j, hx8 j] at he
    unfold profileR09_02
    nlinarith only [he]
  apply profileR09_02_no_moments x0 x1 x2 x3 x4 x5 x6 x7 x8 hp
  · have hm := label_sum_moment A labelR11_02 0 1
    rw [hG] at hm
    have hv : (∑ i ∈ Finset.univ.filter (fun i => labelR11_02 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => labelR11_02 k = 1), gramR11_02 i k) = (-1 : ℤ) := by decide +kernel
    rw [hv] at hm
    simpa only [hx0, hx1] using hm
  · have hm := label_sum_moment A labelR11_02 0 2
    rw [hG] at hm
    have hv : (∑ i ∈ Finset.univ.filter (fun i => labelR11_02 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => labelR11_02 k = 2), gramR11_02 i k) = (-1 : ℤ) := by decide +kernel
    rw [hv] at hm
    simpa only [hx0, hx2] using hm
  · have hm := label_sum_moment A labelR11_02 0 3
    rw [hG] at hm
    have hv : (∑ i ∈ Finset.univ.filter (fun i => labelR11_02 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => labelR11_02 k = 3), gramR11_02 i k) = (-1 : ℤ) := by decide +kernel
    rw [hv] at hm
    simpa only [hx0, hx3] using hm
  · have hm := label_sum_moment A labelR11_02 0 4
    rw [hG] at hm
    have hv : (∑ i ∈ Finset.univ.filter (fun i => labelR11_02 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => labelR11_02 k = 4), gramR11_02 i k) = (-2 : ℤ) := by decide +kernel
    rw [hv] at hm
    simpa only [hx0, hx4] using hm

end Hadamard
