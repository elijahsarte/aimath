module

public import Hadamard.Bounds.TemplateBridge
public import Hadamard.Certificates.TemplateProfiles.Profile15
@[expose] public section

namespace Hadamard
open scoped BigOperators

def labelR11_15 : Fin 23 → Fin 5 := ![0, 0, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4]
def coeffR11_15 : Fin 5 → ℤ := ![10, 10, 7, 7, 5]
def gramR11_15 : ZMatrix 23 := Matrix.of fun i j =>
  if i = j then 23 else if labelR11_15 i = labelR11_15 j then 3 else -1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem inverseR11_15 : gramR11_15 * labelInverse labelR11_15 coeffR11_15 280 125 =
    (20*280*125 : ℤ) • (1 : ZMatrix 23) := by
  have h : ∀ i j : Fin 23, (gramR11_15 * labelInverse labelR11_15 coeffR11_15 280 125) i j =
      ((20*280*125 : ℤ) • (1 : ZMatrix 23)) i j := by
    intro i
    fin_cases i <;> decide +kernel
  ext i j
  exact h i j

-- Full matrix exclusion, using the R09 scalar certificate and R10 bridge.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem no_gramR11_15 {A : ZMatrix 23} (hA : IsSign A) (hd : A.det ≠ 0)
    (hG : gram A = gramR11_15) : False := by
  have h0 (j : Fin 23) := label_sum_domain (k := 2) labelR11_15 0 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h1 (j : Fin 23) := label_sum_domain (k := 2) labelR11_15 1 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h2 (j : Fin 23) := label_sum_domain (k := 5) labelR11_15 2 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h3 (j : Fin 23) := label_sum_domain (k := 5) labelR11_15 3 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h4 (j : Fin 23) := label_sum_domain (k := 9) labelR11_15 4 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  let x0 : Fin 23 → Fin 3 := fun j => Classical.choose (h0 j)
  let x1 : Fin 23 → Fin 3 := fun j => Classical.choose (h1 j)
  let x2 : Fin 23 → Fin 6 := fun j => Classical.choose (h2 j)
  let x3 : Fin 23 → Fin 6 := fun j => Classical.choose (h3 j)
  let x4 : Fin 23 → Fin 10 := fun j => Classical.choose (h4 j)
  have hx0 (j : Fin 23) : labelSum labelR11_15 (fun i => A i j) 0 = 2*((x0 j).val : ℤ)-2 := Classical.choose_spec (h0 j)
  have hx1 (j : Fin 23) : labelSum labelR11_15 (fun i => A i j) 1 = 2*((x1 j).val : ℤ)-2 := Classical.choose_spec (h1 j)
  have hx2 (j : Fin 23) : labelSum labelR11_15 (fun i => A i j) 2 = 2*((x2 j).val : ℤ)-5 := Classical.choose_spec (h2 j)
  have hx3 (j : Fin 23) : labelSum labelR11_15 (fun i => A i j) 3 = 2*((x3 j).val : ℤ)-5 := Classical.choose_spec (h3 j)
  have hx4 (j : Fin 23) : labelSum labelR11_15 (fun i => A i j) 4 = 2*((x4 j).val : ℤ)-9 := Classical.choose_spec (h4 j)
  have hp (j : Fin 23) : profileR09_15 (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) := by
    have he := label_profile_equation A labelR11_15 coeffR11_15 280 125 hA hd (by rw [hG]; exact inverseR11_15) j
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at he
    change 3*280*125 - 4*125*(10*(labelSum labelR11_15 (fun i => A i j) 0)^2 + (10*(labelSum labelR11_15 (fun i => A i j) 1)^2 + (7*(labelSum labelR11_15 (fun i => A i j) 2)^2 + (7*(labelSum labelR11_15 (fun i => A i j) 3)^2 + (5*(labelSum labelR11_15 (fun i => A i j) 4)^2 + 0))))) + 20*(10*labelSum labelR11_15 (fun i => A i j) 0 + (10*labelSum labelR11_15 (fun i => A i j) 1 + (7*labelSum labelR11_15 (fun i => A i j) 2 + (7*labelSum labelR11_15 (fun i => A i j) 3 + (5*labelSum labelR11_15 (fun i => A i j) 4 + 0)))))^2 = 0 at he
    rw [hx0 j, hx1 j, hx2 j, hx3 j, hx4 j] at he
    unfold profileR09_15
    nlinarith only [he]
  apply profileR09_15_no_moments x0 x1 x2 x3 x4 hp
  · have hm := label_sum_moment A labelR11_15 0 0
    rw [hG] at hm
    have hv : (∑ i ∈ Finset.univ.filter (fun i => labelR11_15 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => labelR11_15 k = 0), gramR11_15 i k) = (52 : ℤ) := by decide +kernel
    rw [hv] at hm
    simpa only [hx0, pow_two] using hm
  · have hm := label_sum_moment A labelR11_15 0 1
    rw [hG] at hm
    have hv : (∑ i ∈ Finset.univ.filter (fun i => labelR11_15 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => labelR11_15 k = 1), gramR11_15 i k) = (-4 : ℤ) := by decide +kernel
    rw [hv] at hm
    simpa only [hx0, hx1] using hm
  · have hm := label_sum_moment A labelR11_15 0 3
    rw [hG] at hm
    have hv : (∑ i ∈ Finset.univ.filter (fun i => labelR11_15 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => labelR11_15 k = 3), gramR11_15 i k) = (-10 : ℤ) := by decide +kernel
    rw [hv] at hm
    simpa only [hx0, hx3] using hm
  · have hm := label_sum_moment A labelR11_15 1 1
    rw [hG] at hm
    have hv : (∑ i ∈ Finset.univ.filter (fun i => labelR11_15 i = 1),
      ∑ k ∈ Finset.univ.filter (fun k => labelR11_15 k = 1), gramR11_15 i k) = (52 : ℤ) := by decide +kernel
    rw [hv] at hm
    simpa only [hx1, pow_two] using hm
  · have hm := label_sum_moment A labelR11_15 1 2
    rw [hG] at hm
    have hv : (∑ i ∈ Finset.univ.filter (fun i => labelR11_15 i = 1),
      ∑ k ∈ Finset.univ.filter (fun k => labelR11_15 k = 2), gramR11_15 i k) = (-10 : ℤ) := by decide +kernel
    rw [hv] at hm
    simpa only [hx1, hx2] using hm
  · have hm := label_sum_moment A labelR11_15 2 2
    rw [hG] at hm
    have hv : (∑ i ∈ Finset.univ.filter (fun i => labelR11_15 i = 2),
      ∑ k ∈ Finset.univ.filter (fun k => labelR11_15 k = 2), gramR11_15 i k) = (175 : ℤ) := by decide +kernel
    rw [hv] at hm
    simpa only [hx2, pow_two] using hm
  · have hm := label_sum_moment A labelR11_15 2 4
    rw [hG] at hm
    have hv : (∑ i ∈ Finset.univ.filter (fun i => labelR11_15 i = 2),
      ∑ k ∈ Finset.univ.filter (fun k => labelR11_15 k = 4), gramR11_15 i k) = (-45 : ℤ) := by decide +kernel
    rw [hv] at hm
    simpa only [hx2, hx4] using hm
  · have hm := label_sum_moment A labelR11_15 3 4
    rw [hG] at hm
    have hv : (∑ i ∈ Finset.univ.filter (fun i => labelR11_15 i = 3),
      ∑ k ∈ Finset.univ.filter (fun k => labelR11_15 k = 4), gramR11_15 i k) = (-45 : ℤ) := by decide +kernel
    rw [hv] at hm
    simpa only [hx3, hx4] using hm

end Hadamard
