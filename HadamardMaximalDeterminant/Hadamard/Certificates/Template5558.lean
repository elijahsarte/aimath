module

public import Hadamard.Bounds.TemplateBridge
@[expose] public section

namespace Hadamard
open scoped BigOperators

def label5558 : Fin 23 → Fin 4 := ![0,0,0,0,0,1,1,1,1,1,2,2,2,2,2,3,3,3,3,3,3,3,3]
def coeff5558 : Fin 4 → ℤ := ![13,13,13,10]
def gram5558 : ZMatrix 23 := Matrix.of fun i j =>
  if i = j then 23 else if label5558 i = label5558 j then 3 else -1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem inverse5558 : gram5558 * labelInverse label5558 coeff5558 520 245 =
    (20*520*245 : ℤ) • (1 : ZMatrix 23) := by
  have h : ∀ i j : Fin 23, (gram5558 * labelInverse label5558 coeff5558 520 245) i j =
      ((20*520*245 : ℤ) • (1 : ZMatrix 23)) i j := by
    intro i
    fin_cases i <;> decide +kernel
  ext i j
  exact h i j

-- Complete matrix exclusion of the specific four-block template.
set_option maxHeartbeats 1000000 in
theorem no_gram5558 {A : ZMatrix 23} (hA : IsSign A) (hd : A.det ≠ 0)
    (hG : gram A = gram5558) : False := by
  have h0 (j : Fin 23) := label_sum_domain (k := 5) label5558 0 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h1 (j : Fin 23) := label_sum_domain (k := 5) label5558 1 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h2 (j : Fin 23) := label_sum_domain (k := 5) label5558 2 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  have h3 (j : Fin 23) := label_sum_domain (k := 8) label5558 3 (fun i => A i j) (fun i => hA i j) (by decide +kernel)
  let a : Fin 23 → Fin 6 := fun j => Classical.choose (h0 j)
  let b : Fin 23 → Fin 6 := fun j => Classical.choose (h1 j)
  let c : Fin 23 → Fin 6 := fun j => Classical.choose (h2 j)
  let d : Fin 23 → Fin 9 := fun j => Classical.choose (h3 j)
  have ha (j : Fin 23) : labelSum label5558 (fun i => A i j) 0 = 2*((a j).val : ℤ)-5 := Classical.choose_spec (h0 j)
  have hb (j : Fin 23) : labelSum label5558 (fun i => A i j) 1 = 2*((b j).val : ℤ)-5 := Classical.choose_spec (h1 j)
  have hc (j : Fin 23) : labelSum label5558 (fun i => A i j) 2 = 2*((c j).val : ℤ)-5 := Classical.choose_spec (h2 j)
  have hd' (j : Fin 23) : labelSum label5558 (fun i => A i j) 3 = 2*((d j).val : ℤ)-8 := Classical.choose_spec (h3 j)
  have hp (j : Fin 23) : profile5558 (a j) (b j) (c j) (d j) := by
    have he := label_profile_equation A label5558 coeff5558 520 245 hA hd (by rw [hG]; exact inverse5558) j
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at he
    -- Use the chosen sign counts; numerical coefficients are exact.
    change 3*520*245 - 4*245*(13*(labelSum label5558 (fun i => A i j) 0)^2 +
      (13*(labelSum label5558 (fun i => A i j) 1)^2 +
      (13*(labelSum label5558 (fun i => A i j) 2)^2 +
      (10*(labelSum label5558 (fun i => A i j) 3)^2 + 0)))) +
      20*(13*labelSum label5558 (fun i => A i j) 0 +
      (13*labelSum label5558 (fun i => A i j) 1 +
      (13*labelSum label5558 (fun i => A i j) 2 +
      (10*labelSum label5558 (fun i => A i j) 3 + 0))))^2 = 0 at he
    rw [ha j, hb j, hc j, hd' j] at he
    unfold profile5558 profile5 profile8
    nlinarith only [he]
  have hm1 := label_sum_moment A label5558 0 0
  have hm2 := label_sum_moment A label5558 0 1
  rw [hG] at hm1 hm2
  have hv1 : (∑ i ∈ Finset.univ.filter (fun i => label5558 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => label5558 k = 0), gram5558 i k) = 175 := by decide +kernel
  have hv2 : (∑ i ∈ Finset.univ.filter (fun i => label5558 i = 0),
      ∑ k ∈ Finset.univ.filter (fun k => label5558 k = 1), gram5558 i k) = -25 := by decide +kernel
  rw [hv1] at hm1
  rw [hv2] at hm2
  apply profile5558_no_moments a b c d hp
  · simpa only [ha, profile5, pow_two] using hm1
  · simpa only [ha, hb, profile5] using hm2

end Hadamard
