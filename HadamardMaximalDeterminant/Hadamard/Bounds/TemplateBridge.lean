module

public import Hadamard.Bounds.TemplateInverse
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- A partition is represented by a label on every row, so the argument does
-- not assume any particular order or size of its blocks.
def labelSum {r b : ℕ} (label : Fin r → Fin b) (x : Fin r → ℤ) (k : Fin b) : ℤ :=
  ∑ i, if label i = k then x i else 0

theorem weighted_label_sum {r b : ℕ} (label : Fin r → Fin b)
    (x : Fin r → ℤ) (w : Fin b → ℤ) :
    (∑ i, w (label i) * x i) = ∑ k, w k * labelSum label x k := by
  symm
  calc
    _ = ∑ k : Fin b, ∑ i : Fin r, (if label i = k then w k * x i else 0) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [labelSum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      split <;> simp_all
    _ = ∑ i : Fin r, ∑ k : Fin b, (if label i = k then w k * x i else 0) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      simp [eq_comm]

-- The inverse certificate is a diagonal term, a block term, and a rank-one term.
def labelInverse {r b : ℕ} (label : Fin r → Fin b) (a : Fin b → ℤ)
    (L W : ℤ) : ZMatrix r := Matrix.of fun i j =>
  (if i = j then L*W else 0) - 4*W*(if label i = label j then a (label j) else 0) +
    20*a (label i)*a (label j)

theorem label_inverse_quadratic {r b : ℕ} (label : Fin r → Fin b)
    (a : Fin b → ℤ) (L W : ℤ) (x : Fin r → ℤ) :
    (∑ k, (∑ i, x i * labelInverse label a L W i k) * x k) =
      L*W*(∑ i, x i^2) - 4*W*(∑ k, a k*(labelSum label x k)^2) +
      20*(∑ k, a k*labelSum label x k)^2 := by
  let s := labelSum label x
  let z : ℤ := ∑ k, a k*s k
  have hz : (∑ i, a (label i)*x i) = z := weighted_label_sum label x a
  have hi (k : Fin r) : (∑ i, x i * labelInverse label a L W i k) =
      L*W*x k - 4*W*a (label k)*s (label k) + 20*a (label k)*z := by
    calc
      _ = ∑ i : Fin r, ((if i = k then L*W*x i else 0) -
          4*W*a (label k)*(if label i = label k then x i else 0) +
          20*a (label k)*(a (label i)*x i)) := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [labelInverse, Matrix.of_apply]
        split <;> split <;> ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hz]
        simp [s, labelSum]
  calc
    _ = ∑ k : Fin r, (L*W*x k^2 - 4*W*(a (label k)*s (label k)*x k) +
        20*z*(a (label k)*x k)) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [hi]
      ring
    _ = L*W*(∑ i, x i^2) - 4*W*(∑ k, a (label k)*s (label k)*x k) + 20*z*z := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hz]
    _ = _ := by
      rw [weighted_label_sum label x (fun k => a k*s k)]
      change L*W*(∑ i, x i^2) - 4*W*(∑ k, a k*s k*s k) + 20*z*z = _
      have he : (∑ k, a k*s k*s k) = ∑ k, a k*(s k)^2 := by
        apply Finset.sum_congr rfl
        intro k _
        ring
      rw [he]
      change L*W*(∑ i, x i^2) - 4*W*(∑ k, a k*(s k)^2) + 20*z*z =
        L*W*(∑ i, x i^2) - 4*W*(∑ k, a k*(s k)^2) + 20*z^2
      ring

-- Transport the certified rational inverse-column identity back to integers.
theorem integer_inverse_column {n : ℕ} (A K : ZMatrix n) (t : ℤ)
    (hA : A.det ≠ 0) (hK : gram A * K = t • (1 : ZMatrix n)) (j : Fin n) :
    (∑ k, (∑ i, A i j*K i k)*A k j) = t := by
  let R : Matrix (Fin n) (Fin n) ℚ := A.map (fun x : ℤ => (x : ℚ))
  let S : Matrix (Fin n) (Fin n) ℚ := K.map (fun x : ℤ => (x : ℚ))
  have hd : R.det ≠ 0 := by
    change (A.map (fun x : ℤ => (x : ℚ))).det ≠ 0
    rw [← Int.cast_det]
    exact_mod_cast hA
  have hh : (R * R.transpose) * S = (t : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) := by
    ext i k
    have h := congrArg (fun M : ZMatrix n => M i k) hK
    simp only [Matrix.mul_apply, gram_apply, Matrix.smul_apply] at h
    simp only [R, S, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.smul_apply]
    by_cases he : i = k
    · subst k
      simp at h ⊢
      exact_mod_cast h
    · simp [he] at h ⊢
      exact_mod_cast h
  have h := scaled_inverse_column_quadratic R S (t : ℚ) hd hh j
  change (∑ k, (∑ i, (A i j : ℚ)*(K i k : ℚ))*(A k j : ℚ)) = (t : ℚ) at h
  exact_mod_cast h

-- The actual column equation, not an assumed scalar constraint.
theorem label_profile_equation {b : ℕ} (A : ZMatrix 23) (label : Fin 23 → Fin b)
    (a : Fin b → ℤ) (L W : ℤ) (hA : IsSign A) (hd : A.det ≠ 0)
    (hK : gram A * labelInverse label a L W = (20*L*W) • (1 : ZMatrix 23))
    (j : Fin 23) :
    3*L*W - 4*W*(∑ k, a k*(labelSum label (fun i => A i j) k)^2) +
      20*(∑ k, a k*labelSum label (fun i => A i j) k)^2 = 0 := by
  have h := integer_inverse_column A (labelInverse label a L W) (20*L*W) hd hK j
  rw [label_inverse_quadratic] at h
  have hs : (∑ i : Fin 23, (A i j)^2) = 23 := by
    calc
      _ = ∑ _i : Fin 23, (1 : ℤ) := Finset.sum_congr rfl (fun i _ => by
        rw [pow_two]; exact sign_sq (hA i j))
      _ = _ := by simp
  rw [hs] at h
  nlinarith only [h]

-- Actual aggregate moments follow from the integer Gram entries.
theorem label_sum_moment {r c b : ℕ} (A : Matrix (Fin r) (Fin c) ℤ)
    (label : Fin r → Fin b) (u v : Fin b) :
    (∑ j, labelSum label (fun i => A i j) u * labelSum label (fun i => A i j) v) =
      ∑ i ∈ Finset.univ.filter (fun i => label i = u),
        ∑ k ∈ Finset.univ.filter (fun k => label k = v), gram A i k := by
  simpa only [labelSum, Finset.sum_filter] using
    block_sum_moment A (Finset.univ.filter (fun i => label i = u))
      (Finset.univ.filter (fun i => label i = v))

-- The domain of each block sum follows directly from the number of +1 entries.
theorem label_sum_domain {r b k : ℕ} (label : Fin r → Fin b) (u : Fin b)
    (x : Fin r → ℤ) (hx : ∀ i, x i = 1 ∨ x i = -1)
    (hk : (Finset.univ.filter (fun i => label i = u)).card = k) :
    ∃ z : Fin (k+1), labelSum label x u = 2*(z.val : ℤ)-k := by
  let S : Finset (Fin r) := Finset.univ.filter (fun i => label i = u)
  let c : ℤ := ∑ i ∈ S, bit (x i)
  have hc0 : 0 ≤ c := by
    apply Finset.sum_nonneg
    intro i _
    unfold bit
    split <;> norm_num
  have hc1 : c ≤ (k : ℤ) := by
    calc
      _ ≤ ∑ _i ∈ S, (1 : ℤ) := by
        apply Finset.sum_le_sum
        intro i _
        unfold bit
        split <;> norm_num
      _ = _ := by simp [S, hk]
  have hs : labelSum label x u = (k : ℤ)-2*c := by
    calc
      _ = ∑ i ∈ S, x i := by simp [labelSum, S, Finset.sum_filter]
      _ = ∑ i ∈ S, (1-2*bit (x i)) := Finset.sum_congr rfl (fun i _ => sign_as_bit (hx i))
      _ = _ := by simp [Finset.sum_sub_distrib, ← Finset.mul_sum, c, S, hk]
  let a : ℤ := (k : ℤ)-c
  have ha0 : 0 ≤ a := by dsimp [a]; omega
  have hac : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha0
  have ha : a.toNat < k+1 := by dsimp [a] at hac; omega
  refine ⟨⟨a.toNat, ha⟩, ?_⟩
  change labelSum label x u = 2*(a.toNat : ℤ)-k
  rw [hs, hac]
  dsimp [a]
  ring

end Hadamard
