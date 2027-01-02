import ScaledFee

namespace Pebbling.Row

def quarter (A X Y B : ℕ) :=
  if A = 1 ∧ B = 1 then
    if X%4 = 0 ∧ Y%4 = 0 then 2 else if X%4 = 1 ∧ Y%4 = 1 then 4 else 3
  else scaled A X Y B

theorem quarter_bound (A X Y B : ℕ) :
    2*(X/2+Y/2)+quarter A X Y B ≤
      (X+1)/2+(Y+1)/2+A+B+gain X Y+gain Y X+(arm A X+arm B Y) := by
  unfold quarter
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩ := h
    have half (z : ℕ) : arm 1 z = (z/2+1)/2 := by unfold arm; omega
    rw [half,half]
    have one (x y : ℕ) : x/2+(y/2+1)/2 ≤ (x+1)/2+gain x y := by unfold gain; omega
    have f := one X Y
    have g := one Y X
    split
    · omega
    split
    · rename_i h
      have l : gain X Y = Y/4 := by unfold gain; omega
      have r : gain Y X = X/4 := by unfold gain; omega
      omega
    by_cases left : X/2%2 = 1
    · omega
    by_cases right : Y/2%2 = 1
    · omega
    have l : gain X Y = Y/4 := by unfold gain; omega
    have r : gain Y X = X/4 := by unfold gain; omega
    omega
  exact scaled_bound _ _ _ _

theorem quarter_change (A X Y B Z W : ℕ) :
    quarter A Z W B ≤ quarter A X Y B+2 := by
  unfold quarter
  by_cases h : A = 1 ∧ B = 1
  · rw [ite_eq_left h,ite_eq_left h]
    split_ifs <;> omega
  rw [ite_eq_right h,ite_eq_right h]
  have := scaled_change A X Y B Z W
  omega

theorem quarter_step (A X Y B Z W : ℕ) (add : Z+W = X+Y+1) :
    quarter A Z W B ≤ quarter A X Y B+1 := by
  unfold quarter
  by_cases h : A = 1 ∧ B = 1
  · rw [ite_eq_left h,ite_eq_left h]
    split_ifs <;> omega
  rw [ite_eq_right h,ite_eq_right h]
  exact scaled_change _ _ _ _ _ _

theorem quarter_zero (A X Y B q : ℕ) (off : A+X+Y+B = 4*q+4)
    (zero : quarter A X Y B = 0) :
    A = 0 ∧ B = 0 ∧ X%2 = 0 ∧ Y%2 = 0 := by
  apply scaled_zero _ _ _ _ q off
  unfold quarter at zero
  split_ifs at zero; omega

end Pebbling.Row
