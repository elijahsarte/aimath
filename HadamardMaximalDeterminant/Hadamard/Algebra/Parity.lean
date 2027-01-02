module

public import Hadamard.Core
@[expose] public section

namespace Hadamard
open scoped BigOperators

def bit (x : ℤ) : ℤ := if x = -1 then 1 else 0

theorem sign_as_bit {x : ℤ} (h : x = 1 ∨ x = -1) : x = 1 - 2 * bit x := by
  rcases h with h | h <;> norm_num [h, bit]

def negCount {κ : Type*} [Fintype κ] (u : κ → ℤ) : ℤ := ∑ k, bit (u k)

def overlap {κ : Type*} [Fintype κ] (u v : κ → ℤ) : ℤ := ∑ k, bit (u k) * bit (v k)

def rowDot {κ : Type*} [Fintype κ] (u v : κ → ℤ) : ℤ := ∑ k, u k * v k

theorem dot_count {κ : Type*} [Fintype κ] {u v : κ → ℤ}
    (hu : ∀ k, u k = 1 ∨ u k = -1) (hv : ∀ k, v k = 1 ∨ v k = -1) :
    rowDot u v = (Fintype.card κ : ℤ) - 2 * negCount u - 2 * negCount v + 4 * overlap u v := by
  unfold rowDot negCount overlap
  calc
    (∑ k, u k * v k) = ∑ k, (1 - 2 * bit (u k) - 2 * bit (v k) + 4 * (bit (u k) * bit (v k))) := by
      apply Finset.sum_congr rfl
      intro k _
      calc
        u k * v k = (1 - 2 * bit (u k)) * (1 - 2 * bit (v k)) :=
          congrArg₂ (· * ·) (sign_as_bit (hu k)) (sign_as_bit (hv k))
        _ = _ := by ring
    _ = _ := by simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

theorem odd_order_no_orthogonality {κ : Type*} [Fintype κ] {u v : κ → ℤ}
    (hu : ∀ k, u k = 1 ∨ u k = -1) (hv : ∀ k, v k = 1 ∨ v k = -1)
    (hn : Fintype.card κ % 2 = 1) : rowDot u v ≠ 0 := by
  intro hz
  have hd := dot_count hu hv
  omega

theorem same_type_mod_four {κ : Type*} [Fintype κ] {u v : κ → ℤ}
    (hu : ∀ k, u k = 1 ∨ u k = -1) (hv : ∀ k, v k = 1 ∨ v k = -1)
    (hp : negCount u % 2 = negCount v % 2) :
    rowDot u v % 4 = (Fintype.card κ : ℤ) % 4 := by
  have hd := dot_count hu hv
  omega

theorem opposite_type_mod_four {κ : Type*} [Fintype κ] {u v : κ → ℤ}
    (hu : ∀ k, u k = 1 ∨ u k = -1) (hv : ∀ k, v k = 1 ∨ v k = -1)
    (hp : negCount u % 2 ≠ negCount v % 2) :
    rowDot u v % 4 = ((Fintype.card κ : ℤ) + 2) % 4 := by
  have hd := dot_count hu hv
  omega

theorem three_orthogonal_order {κ : Type*} [Fintype κ] {u v w : κ → ℤ}
    (hu : ∀ k, u k = 1 ∨ u k = -1) (hv : ∀ k, v k = 1 ∨ v k = -1)
    (hw : ∀ k, w k = 1 ∨ w k = -1)
    (huv : rowDot u v = 0) (huw : rowDot u w = 0) (hvw : rowDot v w = 0) :
    Fintype.card κ % 4 = 0 := by
  have h1 := dot_count hu hv
  have h2 := dot_count hu hw
  have h3 := dot_count hv hw
  omega

-- Negation exchanges the two row parity classes at odd order.
theorem negCount_neg {κ : Type*} [Fintype κ] {u : κ → ℤ}
    (hu : ∀ k, u k = 1 ∨ u k = -1) :
    negCount (fun k => -u k) = (Fintype.card κ : ℤ) - negCount u := by
  unfold negCount
  calc
    (∑ k : κ, bit (-u k)) = ∑ k : κ, (1 - bit (u k)) := by
      apply Finset.sum_congr rfl
      intro k _
      rcases hu k with h | h <;> norm_num [h, bit]
    _ = _ := by simp [Finset.sum_sub_distrib]

-- Choose a representative of a sign row with an even number of negative entries.
def evenRow {κ : Type*} [Fintype κ] (u : κ → ℤ) : κ → ℤ :=
  if negCount u % 2 = 0 then u else fun k => -u k

theorem evenRow_sign {κ : Type*} [Fintype κ] {u : κ → ℤ}
    (hu : ∀ k, u k = 1 ∨ u k = -1) (k : κ) :
    evenRow u k = 1 ∨ evenRow u k = -1 := by
  unfold evenRow
  split
  · exact hu k
  · rcases hu k with h | h <;> norm_num [h]

theorem evenRow_even {κ : Type*} [Fintype κ] {u : κ → ℤ}
    (hu : ∀ k, u k = 1 ∨ u k = -1) (hn : Fintype.card κ % 2 = 1) :
    negCount (evenRow u) % 2 = 0 := by
  unfold evenRow
  split
  · assumption
  · rw [negCount_neg hu]
    omega

theorem odd_normalized_dot_mod_four {κ : Type*} [Fintype κ] {u v : κ → ℤ}
    (hu : ∀ k, u k = 1 ∨ u k = -1) (hv : ∀ k, v k = 1 ∨ v k = -1)
    (hn : Fintype.card κ % 2 = 1) :
    rowDot (evenRow u) (evenRow v) % 4 = (Fintype.card κ : ℤ) % 4 := by
  apply same_type_mod_four (evenRow_sign hu) (evenRow_sign hv)
  rw [evenRow_even hu hn, evenRow_even hv hn]

end Hadamard
