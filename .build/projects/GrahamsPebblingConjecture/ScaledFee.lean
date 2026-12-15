import MatchedCharge
import MatchTax

namespace Pebbling.Row

def scaled (A X Y B : ℕ) :=
  if A = 1 ∧ B = 1 then 2+fee A X Y B
  else if 0 < A+B ∨ (X%2 = 1 ∧ Y%2 = 1 ∧ X/2%2 ≠ Y/2%2) then 1 else 0

theorem scaled_bound (A X Y B : ℕ) :
    2*(X/2+Y/2)+scaled A X Y B ≤
      (X+1)/2+(Y+1)/2+A+B+gain X Y+gain Y X+(arm A X+arm B Y) := by
  have oneway (x y : ℕ) :
      x/2+(y/2+1)/2 ≤ (x+1)/2+gain x y := by unfold gain; omega
  have f := oneway X Y
  have g := oneway Y X
  have half (a i : ℕ) : i/2 ≤ arm a i + (i/2+1)/2 := by unfold arm; omega
  have l := half A X
  have r := half B Y
  have bound := fee_bound A X Y B
  unfold scaled
  split
  · by_cases paid : fee A X Y B = 0 <;> omega
  split
  · rename_i h
    rcases h with pos|⟨i,j,ne⟩
    · omega
    have even (x y) (zero : y/2%2 = 0) : gain x y = (y/2+1)/2 := by
      unfold gain
      omega
    by_cases e : X/2%2 = 0
    · have := even Y X e
      omega
    have := even X Y (by omega)
    omega
  omega

theorem scaled_floor (A X Y B : ℕ) : 3*fee A X Y B ≤ scaled A X Y B := by
  unfold scaled fee
  split_ifs <;> omega

theorem scaled_change (A X Y B Z W : ℕ) :
    scaled A Z W B ≤ scaled A X Y B + 1 := by
  unfold scaled fee
  split_ifs <;> omega

theorem scaled_zero (A X Y B q : ℕ) (off : A+X+Y+B = 4*q+4)
    (zero : scaled A X Y B = 0) :
    A = 0 ∧ B = 0 ∧ X%2 = 0 ∧ Y%2 = 0 := by
  unfold scaled at zero
  split_ifs at zero <;> omega

end Pebbling.Row
#print axioms Pebbling.Row.scaled_bound
