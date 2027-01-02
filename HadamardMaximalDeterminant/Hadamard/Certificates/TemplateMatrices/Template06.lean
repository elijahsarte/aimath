module

public import Hadamard.Bounds.TemplateBridge
public import Hadamard.Certificates.TemplateProfiles.Profile06
@[expose] public section

namespace Hadamard
open scoped BigOperators

def labelR11_06 : Fin 23 → Fin 9 := ![0, 1, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8]
def coeffR11_06 : Fin 9 → ℤ := ![28, 28, 28, 24, 24, 24, 24, 21, 12]
def gramR11_06 : ZMatrix 23 := Matrix.of fun i j =>
  if i = j then 23 else if labelR11_06 i = labelR11_06 j then 3 else -1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem inverseR11_06 : gramR11_06 * labelInverse labelR11_06 coeffR11_06 672 225 =
    (20*672*225 : ℤ) • (1 : ZMatrix 23) := by
  have h : ∀ i j : Fin 23, (gramR11_06 * labelInverse labelR11_06 coeffR11_06 672 225) i j =
      ((20*672*225 : ℤ) • (1 : ZMatrix 23)) i j := by
    intro i
    fin_cases i <;> decide +kernel
  ext i j
  exact h i j

-- Full matrix exclusion, using the R09 scalar certificate and R10 bridge.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem no_gramR11_06 {A : ZMatrix 23} (hA : IsSign A) (hd : A.det ≠ 0)
    (hG : gram A = gramR11_06) : False := by
  have h0 (j : Fin 23) := label_sum_domain (k := 1) labelR11_06 0 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h1 (j : Fin 23) := label_sum_domain (k := 1) labelR11_06 1 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h2 (j : Fin 23) := label_sum_domain (k := 1) labelR11_06 2 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h3 (j : Fin 23) := label_sum_domain (k := 2) labelR11_06 3 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h4 (j : Fin 23) := label_sum_domain (k := 2) labelR11_06 4 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h5 (j : Fin 23) := label_sum_domain (k := 2) labelR11_06 5 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h6 (j : Fin 23) := label_sum_domain (k := 2) labelR11_06 6 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h7 (j : Fin 23) := label_sum_domain (k := 3) labelR11_06 7 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h8 (j : Fin 23) := label_sum_domain (k := 9) labelR11_06 8 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  let x0 : Fin 23 → Fin 2 := fun j => Classical.choose (h0 j)
  let x1 : Fin 23 → Fin 2 := fun j => Classical.choose (h1 j)
  let x2 : Fin 23 → Fin 2 := fun j => Classical.choose (h2 j)
  let x3 : Fin 23 → Fin 3 := fun j => Classical.choose (h3 j)
  let x4 : Fin 23 → Fin 3 := fun j => Classical.choose (h4 j)
  let x5 : Fin 23 → Fin 3 := fun j => Classical.choose (h5 j)
  let x6 : Fin 23 → Fin 3 := fun j => Classical.choose (h6 j)
  let x7 : Fin 23 → Fin 4 := fun j => Classical.choose (h7 j)
  let x8 : Fin 23 → Fin 10 := fun j => Classical.choose (h8 j)
  have hx0 (j : Fin 23) : labelSum labelR11_06 (fun i => A i j) 0 = 2*((x0 j).val : ℤ)-1 := Classical.choose_spec (h0 j)
  have hx1 (j : Fin 23) : labelSum labelR11_06 (fun i => A i j) 1 = 2*((x1 j).val : ℤ)-1 := Classical.choose_spec (h1 j)
  have hx2 (j : Fin 23) : labelSum labelR11_06 (fun i => A i j) 2 = 2*((x2 j).val : ℤ)-1 := Classical.choose_spec (h2 j)
  have hx3 (j : Fin 23) : labelSum labelR11_06 (fun i => A i j) 3 = 2*((x3 j).val : ℤ)-2 := Classical.choose_spec (h3 j)
  have hx4 (j : Fin 23) : labelSum labelR11_06 (fun i => A i j) 4 = 2*((x4 j).val : ℤ)-2 := Classical.choose_spec (h4 j)
  have hx5 (j : Fin 23) : labelSum labelR11_06 (fun i => A i j) 5 = 2*((x5 j).val : ℤ)-2 := Classical.choose_spec (h5 j)
  have hx6 (j : Fin 23) : labelSum labelR11_06 (fun i => A i j) 6 = 2*((x6 j).val : ℤ)-2 := Classical.choose_spec (h6 j)
  have hx7 (j : Fin 23) : labelSum labelR11_06 (fun i => A i j) 7 = 2*((x7 j).val : ℤ)-3 := Classical.choose_spec (h7 j)
  have hx8 (j : Fin 23) : labelSum labelR11_06 (fun i => A i j) 8 = 2*((x8 j).val : ℤ)-9 := Classical.choose_spec (h8 j)
  have hp (j : Fin 23) : profileR09_06 (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (x7 j) (x8 j) := by
    have he := label_profile_equation A labelR11_06 coeffR11_06 672 225 hA hd (by rw [hG]; exact inverseR11_06) j
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at he
    change 3*672*225 - 4*225*(28*(labelSum labelR11_06 (fun i => A i j) 0)^2 + (28*(labelSum labelR11_06 (fun i => A i j) 1)^2 + (28*(labelSum labelR11_06 (fun i => A i j) 2)^2 + (24*(labelSum labelR11_06 (fun i => A i j) 3)^2 + (24*(labelSum labelR11_06 (fun i => A i j) 4)^2 + (24*(labelSum labelR11_06 (fun i => A i j) 5)^2 + (24*(labelSum labelR11_06 (fun i => A i j) 6)^2 + (21*(labelSum labelR11_06 (fun i => A i j) 7)^2 + (12*(labelSum labelR11_06 (fun i => A i j) 8)^2 + 0))))))))) + 20*(28*labelSum labelR11_06 (fun i => A i j) 0 + (28*labelSum labelR11_06 (fun i => A i j) 1 + (28*labelSum labelR11_06 (fun i => A i j) 2 + (24*labelSum labelR11_06 (fun i => A i j) 3 + (24*labelSum labelR11_06 (fun i => A i j) 4 + (24*labelSum labelR11_06 (fun i => A i j) 5 + (24*labelSum labelR11_06 (fun i => A i j) 6 + (21*labelSum labelR11_06 (fun i => A i j) 7 + (12*labelSum labelR11_06 (fun i => A i j) 8 + 0)))))))))^2 = 0 at he
    rw [hx0 j, hx1 j, hx2 j, hx3 j, hx4 j, hx5 j, hx6 j, hx7 j, hx8 j] at he
    unfold profileR09_06
    nlinarith only [he]
  apply profileR09_06_no_moments x0 x1 x2 x3 x4 x5 x6 x7 x8 hp
  · have hm := label_sum_moment A labelR11_06 0 3
    rw [hG] at hm
    have hv : (∑ i ∈ Finset.univ.filter (fun i => labelR11_06 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => labelR11_06 k = 3), gramR11_06 i k) = (-2 : ℤ) := by decide +kernel
    rw [hv] at hm
    simpa only [hx0, hx3] using hm
  · have hm := label_sum_moment A labelR11_06 0 4
    rw [hG] at hm
    have hv : (∑ i ∈ Finset.univ.filter (fun i => labelR11_06 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => labelR11_06 k = 4), gramR11_06 i k) = (-2 : ℤ) := by decide +kernel
    rw [hv] at hm
    simpa only [hx0, hx4] using hm
  · have hm := label_sum_moment A labelR11_06 0 5
    rw [hG] at hm
    have hv : (∑ i ∈ Finset.univ.filter (fun i => labelR11_06 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => labelR11_06 k = 5), gramR11_06 i k) = (-2 : ℤ) := by decide +kernel
    rw [hv] at hm
    simpa only [hx0, hx5] using hm
  · have hm := label_sum_moment A labelR11_06 0 6
    rw [hG] at hm
    have hv : (∑ i ∈ Finset.univ.filter (fun i => labelR11_06 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => labelR11_06 k = 6), gramR11_06 i k) = (-2 : ℤ) := by decide +kernel
    rw [hv] at hm
    simpa only [hx0, hx6] using hm

end Hadamard
