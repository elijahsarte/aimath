module

public import Hadamard.Core
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- Aggregated Gram entries are second moments of column block sums.
theorem block_sum_moment {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℤ)
    (S T : Finset (Fin r)) :
    (∑ j : Fin c, (∑ i ∈ S, A i j) * (∑ k ∈ T, A k j)) =
      ∑ i ∈ S, ∑ k ∈ T, gram A i k := by
  calc
    _ = ∑ j : Fin c, ∑ i ∈ S, ∑ k ∈ T, A i j * A k j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
    _ = ∑ i ∈ S, ∑ j : Fin c, ∑ k ∈ T, A i j * A k j := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [gram_apply]

-- Generic soundness of an integer modular separating certificate. Each column
-- contributes a feature vector, and the target vector is the sum of them.
theorem modular_moment_obstruction {r c : ℕ} (w t : Fin r → ℤ)
    (f : Fin c → Fin r → ℤ)
    (hm : ∀ i, (∑ j, f j i) = t i)
    (hc : ∀ j, (∑ i, w i * f j i) % 3 = 0)
    (ht : (∑ i, w i * t i) % 3 ≠ 0) : False := by
  have he : (∑ j, ∑ i, w i * f j i) = ∑ i, w i * t i := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_sum, hm i]
  have hdiv (j : Fin c) : (∑ i, w i * f j i) =
      3 * ((∑ i, w i * f j i) / 3) := by
    have h := hc j
    omega
  have hs : (∑ j, ∑ i, w i * f j i) =
      3 * (∑ j, (∑ i, w i * f j i) / 3) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => hdiv j)
  rw [← he, hs] at ht
  omega

-- One compact finite profile certificate, evaluated by the kernel. For the
-- block sizes (5,5,5,8), L=520, W=245 and a=(13,13,13,10).
def profile5 (i : Fin 6) : ℤ := 2 * (i.val : ℤ) - 5
def profile8 (i : Fin 9) : ℤ := 2 * (i.val : ℤ) - 8

def profile5558 (a b c : Fin 6) (d : Fin 9) : Prop :=
  3*520*245 - 4*245*(13*(profile5 a ^ 2 + profile5 b ^ 2 + profile5 c ^ 2) +
    10*profile8 d ^ 2) + 20*(13*(profile5 a + profile5 b + profile5 c) +
    10*profile8 d)^2 = 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem profile5558_modular (a b : Fin 6) : ∀ (c : Fin 6) (d : Fin 9),
    profile5558 a b c d → (2*profile5 a ^ 2 + profile5 a * profile5 b) % 3 = 0 := by
  unfold profile5558
  fin_cases a <;> fin_cases b <;> decide +kernel

-- The two moments are forced by a realizing matrix with these block sizes.
-- The remaining matrix-to-profile inverse bridge is a separate proof goal.
theorem profile5558_no_moments (a b c : Fin 23 → Fin 6) (d : Fin 23 → Fin 9)
    (hp : ∀ j, profile5558 (a j) (b j) (c j) (d j))
    (h1 : (∑ j, profile5 (a j)^2) = 175)
    (h2 : (∑ j, profile5 (a j)*profile5 (b j)) = -25) : False := by
  let f : Fin 23 → Fin 2 → ℤ := fun j => ![profile5 (a j)^2, profile5 (a j)*profile5 (b j)]
  have hm : ∀ i : Fin 2, (∑ j, f j i) = (![175, -25] : Fin 2 → ℤ) i := by
    intro i
    fin_cases i
    · simpa [f] using h1
    · simpa [f] using h2
  apply modular_moment_obstruction (![2,1] : Fin 2 → ℤ) (![175,-25] : Fin 2 → ℤ) f hm
  · intro j
    simpa [f, Fin.sum_univ_two] using profile5558_modular (a j) (b j) (c j) (d j) (hp j)
  · norm_num [Fin.sum_univ_two]

end Hadamard
