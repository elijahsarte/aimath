module

public import Hadamard.Bounds.TemplateBridge
public import Hadamard.Certificates.TemplateProfiles.Profile07
@[expose] public section

namespace Hadamard
open scoped BigOperators

def labelR11_07 : Fin 23 → Fin 8 := ![0, 1, 2, 3, 3, 4, 4, 5, 5, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7]
def coeffR11_07 : Fin 8 → ℤ := ![35, 35, 35, 30, 30, 30, 21, 15]
def gramR11_07 : ZMatrix 23 := Matrix.of fun i j =>
  if i = j then 23 else if labelR11_07 i = labelR11_07 j then 3 else -1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem inverseR11_07 : gramR11_07 * labelInverse labelR11_07 coeffR11_07 840 315 =
    (20*840*315 : ℤ) • (1 : ZMatrix 23) := by
  have h : ∀ i j : Fin 23, (gramR11_07 * labelInverse labelR11_07 coeffR11_07 840 315) i j =
      ((20*840*315 : ℤ) • (1 : ZMatrix 23)) i j := by
    intro i
    fin_cases i <;> decide +kernel
  ext i j
  exact h i j

-- Full matrix exclusion, using the R09 scalar certificate and R10 bridge.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem no_gramR11_07 {A : ZMatrix 23} (hA : IsSign A) (hd : A.det ≠ 0)
    (hG : gram A = gramR11_07) : False := by
  have h0 (j : Fin 23) := label_sum_domain (k := 1) labelR11_07 0 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h1 (j : Fin 23) := label_sum_domain (k := 1) labelR11_07 1 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h2 (j : Fin 23) := label_sum_domain (k := 1) labelR11_07 2 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h3 (j : Fin 23) := label_sum_domain (k := 2) labelR11_07 3 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h4 (j : Fin 23) := label_sum_domain (k := 2) labelR11_07 4 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h5 (j : Fin 23) := label_sum_domain (k := 2) labelR11_07 5 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h6 (j : Fin 23) := label_sum_domain (k := 5) labelR11_07 6 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h7 (j : Fin 23) := label_sum_domain (k := 9) labelR11_07 7 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  let x0 : Fin 23 → Fin 2 := fun j => Classical.choose (h0 j)
  let x1 : Fin 23 → Fin 2 := fun j => Classical.choose (h1 j)
  let x2 : Fin 23 → Fin 2 := fun j => Classical.choose (h2 j)
  let x3 : Fin 23 → Fin 3 := fun j => Classical.choose (h3 j)
  let x4 : Fin 23 → Fin 3 := fun j => Classical.choose (h4 j)
  let x5 : Fin 23 → Fin 3 := fun j => Classical.choose (h5 j)
  let x6 : Fin 23 → Fin 6 := fun j => Classical.choose (h6 j)
  let x7 : Fin 23 → Fin 10 := fun j => Classical.choose (h7 j)
  have hx0 (j : Fin 23) : labelSum labelR11_07 (fun i => A i j) 0 = 2*((x0 j).val : ℤ)-1 := Classical.choose_spec (h0 j)
  have hx1 (j : Fin 23) : labelSum labelR11_07 (fun i => A i j) 1 = 2*((x1 j).val : ℤ)-1 := Classical.choose_spec (h1 j)
  have hx2 (j : Fin 23) : labelSum labelR11_07 (fun i => A i j) 2 = 2*((x2 j).val : ℤ)-1 := Classical.choose_spec (h2 j)
  have hx3 (j : Fin 23) : labelSum labelR11_07 (fun i => A i j) 3 = 2*((x3 j).val : ℤ)-2 := Classical.choose_spec (h3 j)
  have hx4 (j : Fin 23) : labelSum labelR11_07 (fun i => A i j) 4 = 2*((x4 j).val : ℤ)-2 := Classical.choose_spec (h4 j)
  have hx5 (j : Fin 23) : labelSum labelR11_07 (fun i => A i j) 5 = 2*((x5 j).val : ℤ)-2 := Classical.choose_spec (h5 j)
  have hx6 (j : Fin 23) : labelSum labelR11_07 (fun i => A i j) 6 = 2*((x6 j).val : ℤ)-5 := Classical.choose_spec (h6 j)
  have hx7 (j : Fin 23) : labelSum labelR11_07 (fun i => A i j) 7 = 2*((x7 j).val : ℤ)-9 := Classical.choose_spec (h7 j)
  have hp (j : Fin 23) : profileR09_07 (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (x7 j) := by
    have he := label_profile_equation A labelR11_07 coeffR11_07 840 315 hA hd (by rw [hG]; exact inverseR11_07) j
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at he
    change 3*840*315 - 4*315*(35*(labelSum labelR11_07 (fun i => A i j) 0)^2 + (35*(labelSum labelR11_07 (fun i => A i j) 1)^2 + (35*(labelSum labelR11_07 (fun i => A i j) 2)^2 + (30*(labelSum labelR11_07 (fun i => A i j) 3)^2 + (30*(labelSum labelR11_07 (fun i => A i j) 4)^2 + (30*(labelSum labelR11_07 (fun i => A i j) 5)^2 + (21*(labelSum labelR11_07 (fun i => A i j) 6)^2 + (15*(labelSum labelR11_07 (fun i => A i j) 7)^2 + 0)))))))) + 20*(35*labelSum labelR11_07 (fun i => A i j) 0 + (35*labelSum labelR11_07 (fun i => A i j) 1 + (35*labelSum labelR11_07 (fun i => A i j) 2 + (30*labelSum labelR11_07 (fun i => A i j) 3 + (30*labelSum labelR11_07 (fun i => A i j) 4 + (30*labelSum labelR11_07 (fun i => A i j) 5 + (21*labelSum labelR11_07 (fun i => A i j) 6 + (15*labelSum labelR11_07 (fun i => A i j) 7 + 0))))))))^2 = 0 at he
    rw [hx0 j, hx1 j, hx2 j, hx3 j, hx4 j, hx5 j, hx6 j, hx7 j] at he
    unfold profileR09_07
    nlinarith only [he]
  apply profileR09_07_no_moments x0 x1 x2 x3 x4 x5 x6 x7 hp
  · have hm := label_sum_moment A labelR11_07 0 6
    rw [hG] at hm
    have hv : (∑ i ∈ Finset.univ.filter (fun i => labelR11_07 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => labelR11_07 k = 6), gramR11_07 i k) = (-5 : ℤ) := by decide +kernel
    rw [hv] at hm
    simpa only [hx0, hx6] using hm

end Hadamard
