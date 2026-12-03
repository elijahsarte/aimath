module

public import Hadamard.Bounds.TemplateBridge
public import Hadamard.Certificates.TemplateProfiles.Profile10
@[expose] public section

namespace Hadamard
open scoped BigOperators

def labelR11_10 : Fin 23 → Fin 7 := ![0, 1, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6]
def coeffR11_10 : Fin 7 → ℤ := ![8, 8, 8, 6, 6, 6, 3]
def gramR11_10 : ZMatrix 23 := Matrix.of fun i j =>
  if i = j then 23 else if labelR11_10 i = labelR11_10 j then 3 else -1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem inverseR11_10 : gramR11_10 * labelInverse labelR11_10 coeffR11_10 192 81 =
    (20*192*81 : ℤ) • (1 : ZMatrix 23) := by
  have h : ∀ i j : Fin 23, (gramR11_10 * labelInverse labelR11_10 coeffR11_10 192 81) i j =
      ((20*192*81 : ℤ) • (1 : ZMatrix 23)) i j := by
    intro i
    fin_cases i <;> decide +kernel
  ext i j
  exact h i j

-- Full matrix exclusion, using the R09 scalar certificate and R10 bridge.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem no_gramR11_10 {A : ZMatrix 23} (hA : IsSign A) (hd : A.det ≠ 0)
    (hG : gram A = gramR11_10) : False := by
  have h0 (j : Fin 23) := label_sum_domain (k := 1) labelR11_10 0 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h1 (j : Fin 23) := label_sum_domain (k := 1) labelR11_10 1 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h2 (j : Fin 23) := label_sum_domain (k := 1) labelR11_10 2 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h3 (j : Fin 23) := label_sum_domain (k := 3) labelR11_10 3 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h4 (j : Fin 23) := label_sum_domain (k := 3) labelR11_10 4 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h5 (j : Fin 23) := label_sum_domain (k := 3) labelR11_10 5 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h6 (j : Fin 23) := label_sum_domain (k := 11) labelR11_10 6 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  let x0 : Fin 23 → Fin 2 := fun j => Classical.choose (h0 j)
  let x1 : Fin 23 → Fin 2 := fun j => Classical.choose (h1 j)
  let x2 : Fin 23 → Fin 2 := fun j => Classical.choose (h2 j)
  let x3 : Fin 23 → Fin 4 := fun j => Classical.choose (h3 j)
  let x4 : Fin 23 → Fin 4 := fun j => Classical.choose (h4 j)
  let x5 : Fin 23 → Fin 4 := fun j => Classical.choose (h5 j)
  let x6 : Fin 23 → Fin 12 := fun j => Classical.choose (h6 j)
  have hx0 (j : Fin 23) : labelSum labelR11_10 (fun i => A i j) 0 = 2*((x0 j).val : ℤ)-1 := Classical.choose_spec (h0 j)
  have hx1 (j : Fin 23) : labelSum labelR11_10 (fun i => A i j) 1 = 2*((x1 j).val : ℤ)-1 := Classical.choose_spec (h1 j)
  have hx2 (j : Fin 23) : labelSum labelR11_10 (fun i => A i j) 2 = 2*((x2 j).val : ℤ)-1 := Classical.choose_spec (h2 j)
  have hx3 (j : Fin 23) : labelSum labelR11_10 (fun i => A i j) 3 = 2*((x3 j).val : ℤ)-3 := Classical.choose_spec (h3 j)
  have hx4 (j : Fin 23) : labelSum labelR11_10 (fun i => A i j) 4 = 2*((x4 j).val : ℤ)-3 := Classical.choose_spec (h4 j)
  have hx5 (j : Fin 23) : labelSum labelR11_10 (fun i => A i j) 5 = 2*((x5 j).val : ℤ)-3 := Classical.choose_spec (h5 j)
  have hx6 (j : Fin 23) : labelSum labelR11_10 (fun i => A i j) 6 = 2*((x6 j).val : ℤ)-11 := Classical.choose_spec (h6 j)
  have hp (j : Fin 23) : profileR09_10 (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) := by
    have he := label_profile_equation A labelR11_10 coeffR11_10 192 81 hA hd (by rw [hG]; exact inverseR11_10) j
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at he
    change 3*192*81 - 4*81*(8*(labelSum labelR11_10 (fun i => A i j) 0)^2 + (8*(labelSum labelR11_10 (fun i => A i j) 1)^2 + (8*(labelSum labelR11_10 (fun i => A i j) 2)^2 + (6*(labelSum labelR11_10 (fun i => A i j) 3)^2 + (6*(labelSum labelR11_10 (fun i => A i j) 4)^2 + (6*(labelSum labelR11_10 (fun i => A i j) 5)^2 + (3*(labelSum labelR11_10 (fun i => A i j) 6)^2 + 0))))))) + 20*(8*labelSum labelR11_10 (fun i => A i j) 0 + (8*labelSum labelR11_10 (fun i => A i j) 1 + (8*labelSum labelR11_10 (fun i => A i j) 2 + (6*labelSum labelR11_10 (fun i => A i j) 3 + (6*labelSum labelR11_10 (fun i => A i j) 4 + (6*labelSum labelR11_10 (fun i => A i j) 5 + (3*labelSum labelR11_10 (fun i => A i j) 6 + 0)))))))^2 = 0 at he
    rw [hx0 j, hx1 j, hx2 j, hx3 j, hx4 j, hx5 j, hx6 j] at he
    unfold profileR09_10
    nlinarith only [he]
  apply profileR09_10_no_moments x0 x1 x2 x3 x4 x5 x6 hp
  · have hm := label_sum_moment A labelR11_10 0 6
    rw [hG] at hm
    have hv : (∑ i ∈ Finset.univ.filter (fun i => labelR11_10 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => labelR11_10 k = 6), gramR11_10 i k) = (-11 : ℤ) := by decide +kernel
    rw [hv] at hm
    simpa only [hx0, hx6] using hm

end Hadamard
