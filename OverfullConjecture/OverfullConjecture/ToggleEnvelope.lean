import Init

namespace ToggleEnvelope

def general (j C a d : Int) : Int :=
  a + d + 2*j - 2 + 2*a*d - (a+d-2)*C

def shore (j C a d : Int) : Int :=
  2*j + a*a + 2*a*d - a - d - (2*a+d-3)*C

def pivot (l w C d : Int) := max l (min w (C-d))

private theorem affine (m b l x u : Int) (hl : l ≤ x) (hu : x ≤ u)
    (left : 0 ≤ m*l+b) (right : 0 ≤ m*u+b) : 0 ≤ m*x+b := by
  by_cases h : 0 ≤ m
  · have := Int.mul_le_mul_of_nonneg_left hl h
    omega
  · have := Int.mul_le_mul_of_nonpos_left (by omega : m ≤ 0) hu
    omega

private theorem minimum (j C l w a d : Int) (hl : l ≤ a) (hu : a ≤ w) :
    shore j C (pivot l w C d) d ≤ shore j C a d := by
  let p := pivot l w C d
  have diff : shore j C a d - shore j C p d =
      (a-p)*(a+p-2*(C-d)-1) := by unfold shore; grind
  have hp : p = max l (min w (C-d)) := rfl
  have prod : 0 ≤ (a-p)*(a+p-2*(C-d)-1) := by
    by_cases h : a < p
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    by_cases he : a = p
    · simp [he]
    · exact Int.mul_nonneg (by omega) (by omega)
  change shore j C p d ≤ _
  omega

def test (j C l w d : Int) : Prop :=
  0 ≤ general j C l d ∧ 0 ≤ general j C w d ∧
  0 ≤ shore j C (pivot l w C d) d

private theorem row (j C l w a d : Int) (hl : l ≤ a) (hu : a ≤ w)
    (h : test j C l w d) : 0 ≤ general j C a d ∧ 0 ≤ shore j C a d := by
  have eq (x : Int) : general j C x d =
      (1+2*d-C)*x + (d+2*j-2-(d-2)*C) := by unfold general; grind
  obtain ⟨left,right,s⟩ := h
  rw [eq] at left right ⊢
  exact ⟨affine _ _ _ _ _ hl hu left right, Int.le_trans s (minimum _ _ _ _ _ _ hl hu)⟩

def feasible (j C a d : Int) := 0 ≤ general j C a d ∧ 0 ≤ shore j C a d

theorem rectangle (j C l w k b a d : Int)
    (hl : l ≤ a) (hw : a ≤ w) (hk : k ≤ d) (hb : d ≤ b)
    (lo : test j C l w k) (hi : test j C l w b) : feasible j C a d := by
  obtain ⟨g₁,s₁⟩ := row _ _ _ _ _ _ hl hw lo
  obtain ⟨g₂,s₂⟩ := row _ _ _ _ _ _ hl hw hi
  have g (x : Int) : general j C a x =
      (1+2*a-C)*x + (a+2*j-2-(a-2)*C) := by unfold general; grind
  have s (x : Int) : shore j C a x =
      (2*a-1-C)*x + (2*j+a*a-a-(2*a-3)*C) := by unfold shore; grind
  unfold feasible
  rw [g,s]
  rw [g] at g₁ g₂
  rw [s] at s₁ s₂
  exact ⟨affine _ _ _ _ _ hk hb g₁ g₂, affine _ _ _ _ _ hk hb s₁ s₂⟩

theorem allSubsets (j C w b : Int) :
    (∀ a d, 0 ≤ a → a ≤ w → 0 ≤ d → d ≤ b → 4 ≤ a+d → feasible j C a d) ↔
    (∀ i, 0 ≤ i → i ≤ 4 → i ≤ w → 4-i ≤ b →
      test j C i w (4-i) ∧ test j C i w b) := by
  constructor
  · intro h i h₀ h₄ hw hb
    have endpoint (d : Int) (hd : 4-i ≤ d) (ub : d ≤ b) : test j C i w d := by
      have valid (a : Int) (lo : i ≤ a) (hi : a ≤ w) :=
        h a d (by omega) hi (by omega) ub (by omega)
      exact ⟨(valid i (by omega) hw).1, (valid w hw (by omega)).1,
        (valid (pivot i w C d) (by unfold pivot; omega) (by unfold pivot; omega)).2⟩
    exact ⟨endpoint _ (by omega) hb, endpoint _ hb (by omega)⟩
  · intro h a d ha hw hd hb hr
    obtain ⟨lo,hi⟩ := h (min a 4) (by omega) (by omega) (by omega) (by omega)
    exact rectangle _ _ _ _ _ _ _ _ (by omega) hw (by omega) hb lo hi

end ToggleEnvelope

#print axioms ToggleEnvelope.allSubsets
