module

public import Hadamard.Bounds.TemplateBridge
public import Hadamard.Certificates.TemplateProfiles.Profile11
@[expose] public section

namespace Hadamard
open scoped BigOperators

def labelR11_11 : Fin 23 → Fin 7 := ![0, 1, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6]
def coeffR11_11 : Fin 7 → ℤ := ![39, 39, 39, 26, 26, 26, 18]
def gramR11_11 : ZMatrix 23 := Matrix.of fun i j =>
  if i = j then 23 else if labelR11_11 i = labelR11_11 j then 3 else -1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem inverseR11_11 : gramR11_11 * labelInverse labelR11_11 coeffR11_11 936 363 =
    (20*936*363 : ℤ) • (1 : ZMatrix 23) := by
  have h : ∀ i j : Fin 23, (gramR11_11 * labelInverse labelR11_11 coeffR11_11 936 363) i j =
      ((20*936*363 : ℤ) • (1 : ZMatrix 23)) i j := by
    intro i
    fin_cases i <;> decide +kernel
  ext i j
  exact h i j

-- Full matrix exclusion, using the R09 scalar certificate and R10 bridge.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem no_gramR11_11 {A : ZMatrix 23} (hA : IsSign A) (hd : A.det ≠ 0)
    (hG : gram A = gramR11_11) : False := by
  have h0 (j : Fin 23) := label_sum_domain (k := 1) labelR11_11 0 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h1 (j : Fin 23) := label_sum_domain (k := 1) labelR11_11 1 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h2 (j : Fin 23) := label_sum_domain (k := 1) labelR11_11 2 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h3 (j : Fin 23) := label_sum_domain (k := 4) labelR11_11 3 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h4 (j : Fin 23) := label_sum_domain (k := 4) labelR11_11 4 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h5 (j : Fin 23) := label_sum_domain (k := 4) labelR11_11 5 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h6 (j : Fin 23) := label_sum_domain (k := 8) labelR11_11 6 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  let x0 : Fin 23 → Fin 2 := fun j => Classical.choose (h0 j)
  let x1 : Fin 23 → Fin 2 := fun j => Classical.choose (h1 j)
  let x2 : Fin 23 → Fin 2 := fun j => Classical.choose (h2 j)
  let x3 : Fin 23 → Fin 5 := fun j => Classical.choose (h3 j)
  let x4 : Fin 23 → Fin 5 := fun j => Classical.choose (h4 j)
  let x5 : Fin 23 → Fin 5 := fun j => Classical.choose (h5 j)
  let x6 : Fin 23 → Fin 9 := fun j => Classical.choose (h6 j)
  have hx0 (j : Fin 23) : labelSum labelR11_11 (fun i => A i j) 0 = 2*((x0 j).val : ℤ)-1 := Classical.choose_spec (h0 j)
  have hx1 (j : Fin 23) : labelSum labelR11_11 (fun i => A i j) 1 = 2*((x1 j).val : ℤ)-1 := Classical.choose_spec (h1 j)
  have hx2 (j : Fin 23) : labelSum labelR11_11 (fun i => A i j) 2 = 2*((x2 j).val : ℤ)-1 := Classical.choose_spec (h2 j)
  have hx3 (j : Fin 23) : labelSum labelR11_11 (fun i => A i j) 3 = 2*((x3 j).val : ℤ)-4 := Classical.choose_spec (h3 j)
  have hx4 (j : Fin 23) : labelSum labelR11_11 (fun i => A i j) 4 = 2*((x4 j).val : ℤ)-4 := Classical.choose_spec (h4 j)
  have hx5 (j : Fin 23) : labelSum labelR11_11 (fun i => A i j) 5 = 2*((x5 j).val : ℤ)-4 := Classical.choose_spec (h5 j)
  have hx6 (j : Fin 23) : labelSum labelR11_11 (fun i => A i j) 6 = 2*((x6 j).val : ℤ)-8 := Classical.choose_spec (h6 j)
  have hp (j : Fin 23) : profileR09_11 (x0 j) (x1 j) (x2 j) (x3 j) (x4 j) (x5 j) (x6 j) := by
    have he := label_profile_equation A labelR11_11 coeffR11_11 936 363 hA hd (by rw [hG]; exact inverseR11_11) j
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at he
    change 3*936*363 - 4*363*(39*(labelSum labelR11_11 (fun i => A i j) 0)^2 + (39*(labelSum labelR11_11 (fun i => A i j) 1)^2 + (39*(labelSum labelR11_11 (fun i => A i j) 2)^2 + (26*(labelSum labelR11_11 (fun i => A i j) 3)^2 + (26*(labelSum labelR11_11 (fun i => A i j) 4)^2 + (26*(labelSum labelR11_11 (fun i => A i j) 5)^2 + (18*(labelSum labelR11_11 (fun i => A i j) 6)^2 + 0))))))) + 20*(39*labelSum labelR11_11 (fun i => A i j) 0 + (39*labelSum labelR11_11 (fun i => A i j) 1 + (39*labelSum labelR11_11 (fun i => A i j) 2 + (26*labelSum labelR11_11 (fun i => A i j) 3 + (26*labelSum labelR11_11 (fun i => A i j) 4 + (26*labelSum labelR11_11 (fun i => A i j) 5 + (18*labelSum labelR11_11 (fun i => A i j) 6 + 0)))))))^2 = 0 at he
    rw [hx0 j, hx1 j, hx2 j, hx3 j, hx4 j, hx5 j, hx6 j] at he
    unfold profileR09_11
    nlinarith only [he]
  apply profileR09_11_no_moments x0 x1 x2 x3 x4 x5 x6 hp
  · have hm := label_sum_moment A labelR11_11 0 3
    rw [hG] at hm
    have hv : (∑ i ∈ Finset.univ.filter (fun i => labelR11_11 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => labelR11_11 k = 3), gramR11_11 i k) = (-4 : ℤ) := by decide +kernel
    rw [hv] at hm
    simpa only [hx0, hx3] using hm
  · have hm := label_sum_moment A labelR11_11 0 6
    rw [hG] at hm
    have hv : (∑ i ∈ Finset.univ.filter (fun i => labelR11_11 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => labelR11_11 k = 6), gramR11_11 i k) = (-8 : ℤ) := by decide +kernel
    rw [hv] at hm
    simpa only [hx0, hx6] using hm
  · have hm := label_sum_moment A labelR11_11 3 6
    rw [hG] at hm
    have hv : (∑ i ∈ Finset.univ.filter (fun i => labelR11_11 i = 3),
      ∑ k ∈ Finset.univ.filter (fun k => labelR11_11 k = 6), gramR11_11 i k) = (-32 : ℤ) := by decide +kernel
    rw [hv] at hm
    simpa only [hx3, hx6] using hm

end Hadamard
