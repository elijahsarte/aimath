module

public import Hadamard.Bounds.TemplateBridge
public import Hadamard.Certificates.TemplateProfiles.Profile09
@[expose] public section

namespace Hadamard
open scoped BigOperators

def labelR11_09 : Fin 23 → Fin 7 := ![0, 1, 2, 3, 3, 4, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6]
def coeffR11_09 : Fin 7 → ℤ := ![77, 77, 77, 66, 42, 42, 42]
def gramR11_09 : ZMatrix 23 := Matrix.of fun i j =>
  if i = j then 23 else if labelR11_09 i = labelR11_09 j then 3 else -1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem inverseR11_09 : gramR11_09 * labelInverse labelR11_09 coeffR11_09 1848 729 =
    (20*1848*729 : ℤ) • (1 : ZMatrix 23) := by
  have h : ∀ i j : Fin 23, (gramR11_09 * labelInverse labelR11_09 coeffR11_09 1848 729) i j =
      ((20*1848*729 : ℤ) • (1 : ZMatrix 23)) i j := by
    intro i
    fin_cases i <;> decide +kernel
  ext i j
  exact h i j

-- Full matrix exclusion, using the R09 scalar certificate and R10 bridge.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem no_gramR11_09 {A : ZMatrix 23} (hA : IsSign A) (hd : A.det ≠ 0)
    (hG : gram A = gramR11_09) : False := by
  have h0 (j : Fin 23) := label_sum_domain (k := 1) labelR11_09 0 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h1 (j : Fin 23) := label_sum_domain (k := 1) labelR11_09 1 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h2 (j : Fin 23) := label_sum_domain (k := 1) labelR11_09 2 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h3 (j : Fin 23) := label_sum_domain (k := 2) labelR11_09 3 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h4 (j : Fin 23) := label_sum_domain (k := 6) labelR11_09 4 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h5 (j : Fin 23) := label_sum_domain (k := 6) labelR11_09 5 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h6 (j : Fin 23) := label_sum_domain (k := 6) labelR11_09 6 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  let x0 : Fin 23 → Fin 2 := fun j => Classical.choose (h0 j)
  let x1 : Fin 23 → Fin 2 := fun j => Classical.choose (h1 j)
  let x2 : Fin 23 → Fin 2 := fun j => Classical.choose (h2 j)
  let x3 : Fin 23 → Fin 3 := fun j => Classical.choose (h3 j)
  let x4 : Fin 23 → Fin 7 := fun j => Classical.choose (h4 j)
  let x5 : Fin 23 → Fin 7 := fun j => Classical.choose (h5 j)
  let x6 : Fin 23 → Fin 7 := fun j => Classical.choose (h6 j)
  have hx0 (j : Fin 23) : labelSum labelR11_09 (fun i => A i j) 0 = 2*((x0 j).val : ℤ)-1 := Classical.choose_spec (h0 j)
  have hx1 (j : Fin 23) : labelSum labelR11_09 (fun i => A i j) 1 = 2*((x1 j).val : ℤ)-1 := Classical.choose_spec (h1 j)
  have hx2 (j : Fin 23) : labelSum labelR11_09 (fun i => A i j) 2 = 2*((x2 j).val : ℤ)-1 := Classical.choose_spec (h2 j)
  have hx3 (j : Fin 23) : labelSum labelR11_09 (fun i => A i j) 3 = 2*((x3 j).val : ℤ)-2 := Classical.choose_spec (h3 j)
  have hx4 (j : Fin 23) : labelSum labelR11_09 (fun i => A i j) 4 = 2*((x4 j).val : ℤ)-6 := Classical.choose_spec (h4 j)
  have hx5 (j : Fin 23) : labelSum labelR11_09 (fun i => A i j) 5 = 2*((x5 j).val : ℤ)-6 := Classical.choose_spec (h5 j)
  have hx6 (j : Fin 23) : labelSum labelR11_09 (fun i => A i j) 6 = 2*((x6 j).val : ℤ)-6 := Classical.choose_spec (h6 j)
  have hp (j : Fin 23) : profileR09_09 (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) := by
    have he := label_profile_equation A labelR11_09 coeffR11_09 1848 729 hA hd (by rw [hG]; exact inverseR11_09) j
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at he
    change 3*1848*729 - 4*729*(77*(labelSum labelR11_09 (fun i => A i j) 0)^2 + (77*(labelSum labelR11_09 (fun i => A i j) 1)^2 + (77*(labelSum labelR11_09 (fun i => A i j) 2)^2 + (66*(labelSum labelR11_09 (fun i => A i j) 3)^2 + (42*(labelSum labelR11_09 (fun i => A i j) 4)^2 + (42*(labelSum labelR11_09 (fun i => A i j) 5)^2 + (42*(labelSum labelR11_09 (fun i => A i j) 6)^2 + 0))))))) + 20*(77*labelSum labelR11_09 (fun i => A i j) 0 + (77*labelSum labelR11_09 (fun i => A i j) 1 + (77*labelSum labelR11_09 (fun i => A i j) 2 + (66*labelSum labelR11_09 (fun i => A i j) 3 + (42*labelSum labelR11_09 (fun i => A i j) 4 + (42*labelSum labelR11_09 (fun i => A i j) 5 + (42*labelSum labelR11_09 (fun i => A i j) 6 + 0)))))))^2 = 0 at he
    rw [hx0 j, hx1 j, hx2 j, hx3 j, hx4 j, hx5 j, hx6 j] at he
    unfold profileR09_09
    nlinarith only [he]
  apply profileR09_09_no_moments x0 x1 x2 x3 x4 x5 x6 hp
  · have hm := label_sum_moment A labelR11_09 0 3
    rw [hG] at hm
    have hv : (∑ i ∈ Finset.univ.filter (fun i => labelR11_09 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => labelR11_09 k = 3), gramR11_09 i k) = (-2 : ℤ) := by decide +kernel
    rw [hv] at hm
    simpa only [hx0, hx3] using hm

end Hadamard
