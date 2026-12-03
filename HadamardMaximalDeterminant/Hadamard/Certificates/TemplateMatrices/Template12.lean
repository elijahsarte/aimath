module

public import Hadamard.Bounds.TemplateBridge
public import Hadamard.Certificates.TemplateProfiles.Profile12
@[expose] public section

namespace Hadamard
open scoped BigOperators

def labelR11_12 : Fin 23 → Fin 7 := ![0, 1, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6]
def coeffR11_12 : Fin 7 → ℤ := ![5, 5, 5, 3, 3, 3, 3]
def gramR11_12 : ZMatrix 23 := Matrix.of fun i j =>
  if i = j then 23 else if labelR11_12 i = labelR11_12 j then 3 else -1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem inverseR11_12 : gramR11_12 * labelInverse labelR11_12 coeffR11_12 120 45 =
    (20*120*45 : ℤ) • (1 : ZMatrix 23) := by
  have h : ∀ i j : Fin 23, (gramR11_12 * labelInverse labelR11_12 coeffR11_12 120 45) i j =
      ((20*120*45 : ℤ) • (1 : ZMatrix 23)) i j := by
    intro i
    fin_cases i <;> decide +kernel
  ext i j
  exact h i j

-- Full matrix exclusion, using the R09 scalar certificate and R10 bridge.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem no_gramR11_12 {A : ZMatrix 23} (hA : IsSign A) (hd : A.det ≠ 0)
    (hG : gram A = gramR11_12) : False := by
  have h0 (j : Fin 23) := label_sum_domain (k := 1) labelR11_12 0 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h1 (j : Fin 23) := label_sum_domain (k := 1) labelR11_12 1 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h2 (j : Fin 23) := label_sum_domain (k := 1) labelR11_12 2 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h3 (j : Fin 23) := label_sum_domain (k := 5) labelR11_12 3 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h4 (j : Fin 23) := label_sum_domain (k := 5) labelR11_12 4 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h5 (j : Fin 23) := label_sum_domain (k := 5) labelR11_12 5 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h6 (j : Fin 23) := label_sum_domain (k := 5) labelR11_12 6 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  let x0 : Fin 23 → Fin 2 := fun j => Classical.choose (h0 j)
  let x1 : Fin 23 → Fin 2 := fun j => Classical.choose (h1 j)
  let x2 : Fin 23 → Fin 2 := fun j => Classical.choose (h2 j)
  let x3 : Fin 23 → Fin 6 := fun j => Classical.choose (h3 j)
  let x4 : Fin 23 → Fin 6 := fun j => Classical.choose (h4 j)
  let x5 : Fin 23 → Fin 6 := fun j => Classical.choose (h5 j)
  let x6 : Fin 23 → Fin 6 := fun j => Classical.choose (h6 j)
  have hx0 (j : Fin 23) : labelSum labelR11_12 (fun i => A i j) 0 = 2*((x0 j).val : ℤ)-1 := Classical.choose_spec (h0 j)
  have hx1 (j : Fin 23) : labelSum labelR11_12 (fun i => A i j) 1 = 2*((x1 j).val : ℤ)-1 := Classical.choose_spec (h1 j)
  have hx2 (j : Fin 23) : labelSum labelR11_12 (fun i => A i j) 2 = 2*((x2 j).val : ℤ)-1 := Classical.choose_spec (h2 j)
  have hx3 (j : Fin 23) : labelSum labelR11_12 (fun i => A i j) 3 = 2*((x3 j).val : ℤ)-5 := Classical.choose_spec (h3 j)
  have hx4 (j : Fin 23) : labelSum labelR11_12 (fun i => A i j) 4 = 2*((x4 j).val : ℤ)-5 := Classical.choose_spec (h4 j)
  have hx5 (j : Fin 23) : labelSum labelR11_12 (fun i => A i j) 5 = 2*((x5 j).val : ℤ)-5 := Classical.choose_spec (h5 j)
  have hx6 (j : Fin 23) : labelSum labelR11_12 (fun i => A i j) 6 = 2*((x6 j).val : ℤ)-5 := Classical.choose_spec (h6 j)
  have hp (j : Fin 23) : profileR09_12 (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) := by
    have he := label_profile_equation A labelR11_12 coeffR11_12 120 45 hA hd (by rw [hG]; exact inverseR11_12) j
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at he
    change 3*120*45 - 4*45*(5*(labelSum labelR11_12 (fun i => A i j) 0)^2 + (5*(labelSum labelR11_12 (fun i => A i j) 1)^2 + (5*(labelSum labelR11_12 (fun i => A i j) 2)^2 + (3*(labelSum labelR11_12 (fun i => A i j) 3)^2 + (3*(labelSum labelR11_12 (fun i => A i j) 4)^2 + (3*(labelSum labelR11_12 (fun i => A i j) 5)^2 + (3*(labelSum labelR11_12 (fun i => A i j) 6)^2 + 0))))))) + 20*(5*labelSum labelR11_12 (fun i => A i j) 0 + (5*labelSum labelR11_12 (fun i => A i j) 1 + (5*labelSum labelR11_12 (fun i => A i j) 2 + (3*labelSum labelR11_12 (fun i => A i j) 3 + (3*labelSum labelR11_12 (fun i => A i j) 4 + (3*labelSum labelR11_12 (fun i => A i j) 5 + (3*labelSum labelR11_12 (fun i => A i j) 6 + 0)))))))^2 = 0 at he
    rw [hx0 j, hx1 j, hx2 j, hx3 j, hx4 j, hx5 j, hx6 j] at he
    unfold profileR09_12
    nlinarith only [he]
  apply profileR09_12_no_moments x0 x1 x2 x3 x4 x5 x6 hp
  · have hm := label_sum_moment A labelR11_12 0 3
    rw [hG] at hm
    have hv : (∑ i ∈ Finset.univ.filter (fun i => labelR11_12 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => labelR11_12 k = 3), gramR11_12 i k) = (-5 : ℤ) := by decide +kernel
    rw [hv] at hm
    simpa only [hx0, hx3] using hm
  · have hm := label_sum_moment A labelR11_12 0 4
    rw [hG] at hm
    have hv : (∑ i ∈ Finset.univ.filter (fun i => labelR11_12 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => labelR11_12 k = 4), gramR11_12 i k) = (-5 : ℤ) := by decide +kernel
    rw [hv] at hm
    simpa only [hx0, hx4] using hm
  · have hm := label_sum_moment A labelR11_12 0 5
    rw [hG] at hm
    have hv : (∑ i ∈ Finset.univ.filter (fun i => labelR11_12 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => labelR11_12 k = 5), gramR11_12 i k) = (-5 : ℤ) := by decide +kernel
    rw [hv] at hm
    simpa only [hx0, hx5] using hm
  · have hm := label_sum_moment A labelR11_12 0 6
    rw [hG] at hm
    have hv : (∑ i ∈ Finset.univ.filter (fun i => labelR11_12 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => labelR11_12 k = 6), gramR11_12 i k) = (-5 : ℤ) := by decide +kernel
    rw [hv] at hm
    simpa only [hx0, hx6] using hm

end Hadamard
