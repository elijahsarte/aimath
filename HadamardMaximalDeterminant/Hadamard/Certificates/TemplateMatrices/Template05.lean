module

public import Hadamard.Bounds.TemplateBridge
public import Hadamard.Certificates.TemplateProfiles.Profile05
@[expose] public section

namespace Hadamard
open scoped BigOperators

def labelR11_05 : Fin 23 → Fin 10 := ![0, 1, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9]
def coeffR11_05 : Fin 10 → ℤ := ![35, 35, 35, 30, 30, 30, 30, 30, 21, 21]
def gramR11_05 : ZMatrix 23 := Matrix.of fun i j =>
  if i = j then 23 else if labelR11_05 i = labelR11_05 j then 3 else -1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem inverseR11_05 : gramR11_05 * labelInverse labelR11_05 coeffR11_05 840 225 =
    (20*840*225 : ℤ) • (1 : ZMatrix 23) := by
  have h : ∀ i j : Fin 23, (gramR11_05 * labelInverse labelR11_05 coeffR11_05 840 225) i j =
      ((20*840*225 : ℤ) • (1 : ZMatrix 23)) i j := by
    intro i
    fin_cases i <;> decide +kernel
  ext i j
  exact h i j

-- Full matrix exclusion, using the R09 scalar certificate and R10 bridge.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem no_gramR11_05 {A : ZMatrix 23} (hA : IsSign A) (hd : A.det ≠ 0)
    (hG : gram A = gramR11_05) : False := by
  have h0 (j : Fin 23) := label_sum_domain (k := 1) labelR11_05 0 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h1 (j : Fin 23) := label_sum_domain (k := 1) labelR11_05 1 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h2 (j : Fin 23) := label_sum_domain (k := 1) labelR11_05 2 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h3 (j : Fin 23) := label_sum_domain (k := 2) labelR11_05 3 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h4 (j : Fin 23) := label_sum_domain (k := 2) labelR11_05 4 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h5 (j : Fin 23) := label_sum_domain (k := 2) labelR11_05 5 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h6 (j : Fin 23) := label_sum_domain (k := 2) labelR11_05 6 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h7 (j : Fin 23) := label_sum_domain (k := 2) labelR11_05 7 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h8 (j : Fin 23) := label_sum_domain (k := 5) labelR11_05 8 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h9 (j : Fin 23) := label_sum_domain (k := 5) labelR11_05 9 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  let x0 : Fin 23 → Fin 2 := fun j => Classical.choose (h0 j)
  let x1 : Fin 23 → Fin 2 := fun j => Classical.choose (h1 j)
  let x2 : Fin 23 → Fin 2 := fun j => Classical.choose (h2 j)
  let x3 : Fin 23 → Fin 3 := fun j => Classical.choose (h3 j)
  let x4 : Fin 23 → Fin 3 := fun j => Classical.choose (h4 j)
  let x5 : Fin 23 → Fin 3 := fun j => Classical.choose (h5 j)
  let x6 : Fin 23 → Fin 3 := fun j => Classical.choose (h6 j)
  let x7 : Fin 23 → Fin 3 := fun j => Classical.choose (h7 j)
  let x8 : Fin 23 → Fin 6 := fun j => Classical.choose (h8 j)
  let x9 : Fin 23 → Fin 6 := fun j => Classical.choose (h9 j)
  have hx0 (j : Fin 23) : labelSum labelR11_05 (fun i => A i j) 0 = 2*((x0 j).val : ℤ)-1 := Classical.choose_spec (h0 j)
  have hx1 (j : Fin 23) : labelSum labelR11_05 (fun i => A i j) 1 = 2*((x1 j).val : ℤ)-1 := Classical.choose_spec (h1 j)
  have hx2 (j : Fin 23) : labelSum labelR11_05 (fun i => A i j) 2 = 2*((x2 j).val : ℤ)-1 := Classical.choose_spec (h2 j)
  have hx3 (j : Fin 23) : labelSum labelR11_05 (fun i => A i j) 3 = 2*((x3 j).val : ℤ)-2 := Classical.choose_spec (h3 j)
  have hx4 (j : Fin 23) : labelSum labelR11_05 (fun i => A i j) 4 = 2*((x4 j).val : ℤ)-2 := Classical.choose_spec (h4 j)
  have hx5 (j : Fin 23) : labelSum labelR11_05 (fun i => A i j) 5 = 2*((x5 j).val : ℤ)-2 := Classical.choose_spec (h5 j)
  have hx6 (j : Fin 23) : labelSum labelR11_05 (fun i => A i j) 6 = 2*((x6 j).val : ℤ)-2 := Classical.choose_spec (h6 j)
  have hx7 (j : Fin 23) : labelSum labelR11_05 (fun i => A i j) 7 = 2*((x7 j).val : ℤ)-2 := Classical.choose_spec (h7 j)
  have hx8 (j : Fin 23) : labelSum labelR11_05 (fun i => A i j) 8 = 2*((x8 j).val : ℤ)-5 := Classical.choose_spec (h8 j)
  have hx9 (j : Fin 23) : labelSum labelR11_05 (fun i => A i j) 9 = 2*((x9 j).val : ℤ)-5 := Classical.choose_spec (h9 j)
  have hp (j : Fin 23) : profileR09_05 (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) (x7 j) (x8 j) (x9 j) := by
    have he := label_profile_equation A labelR11_05 coeffR11_05 840 225 hA hd (by rw [hG]; exact inverseR11_05) j
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at he
    change 3*840*225 - 4*225*(35*(labelSum labelR11_05 (fun i => A i j) 0)^2 + (35*(labelSum labelR11_05 (fun i => A i j) 1)^2 + (35*(labelSum labelR11_05 (fun i => A i j) 2)^2 + (30*(labelSum labelR11_05 (fun i => A i j) 3)^2 + (30*(labelSum labelR11_05 (fun i => A i j) 4)^2 + (30*(labelSum labelR11_05 (fun i => A i j) 5)^2 + (30*(labelSum labelR11_05 (fun i => A i j) 6)^2 + (30*(labelSum labelR11_05 (fun i => A i j) 7)^2 + (21*(labelSum labelR11_05 (fun i => A i j) 8)^2 + (21*(labelSum labelR11_05 (fun i => A i j) 9)^2 + 0)))))))))) + 20*(35*labelSum labelR11_05 (fun i => A i j) 0 + (35*labelSum labelR11_05 (fun i => A i j) 1 + (35*labelSum labelR11_05 (fun i => A i j) 2 + (30*labelSum labelR11_05 (fun i => A i j) 3 + (30*labelSum labelR11_05 (fun i => A i j) 4 + (30*labelSum labelR11_05 (fun i => A i j) 5 + (30*labelSum labelR11_05 (fun i => A i j) 6 + (30*labelSum labelR11_05 (fun i => A i j) 7 + (21*labelSum labelR11_05 (fun i => A i j) 8 + (21*labelSum labelR11_05 (fun i => A i j) 9 + 0))))))))))^2 = 0 at he
    rw [hx0 j, hx1 j, hx2 j, hx3 j, hx4 j, hx5 j, hx6 j, hx7 j, hx8 j, hx9 j] at he
    unfold profileR09_05
    nlinarith only [he]
  apply profileR09_05_no_moments x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 hp

end Hadamard
