import OverfullConjecture.ToggleAll

namespace ToggleAll

def vertex (s w : Int) := min w (max 0 ((s+1)/2))
def score (s r a : Int) := a*(s-a) + min a r

/-- Quadratic loss away from a maximizer, including clipping at either end. -/
theorem stability (s r w a : Int) (ha : 0 ≤ a) (hw : a ≤ w) :
    let k := vertex s w
    score s r a + (a-k)*(a-k) ≤ score s r k + max (k-a) (a-k) := by
  intro k
  have hk : k = min w (max 0 ((s+1)/2)) := rfl
  unfold score
  by_cases h : a < k
  · have t := Int.mul_le_mul_of_nonneg_left (show k+k-1 ≤ s by omega)
      (show 0 ≤ k-a by omega)
    simp only [Int.mul_add, Int.mul_sub, Int.mul_one,
      Int.mul_comm] at t ⊢
    omega
  · by_cases e : a = k
    · subst a
      simp
    have t := Int.mul_le_mul_of_nonneg_left (show s ≤ k+k by omega)
      (show 0 ≤ a-k by omega)
    simp only [Int.mul_add, Int.mul_sub,
      Int.mul_comm] at t ⊢
    omega

theorem optimal (s r w a : Int) (ha : 0 ≤ a) (hw : a ≤ w) :
    score s r a ≤ score s r (vertex s w) := by
  have := stability s r w a ha hw
  let d := a - vertex s w
  have hd : max (-d) d ≤ d*d := by
    by_cases h : d = 0
    · simp [h]
    by_cases p : 0 < d
    · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ d by omega) (show 0 ≤ d by omega)
      rw [Int.mul_one] at this
      omega
    · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ -d by omega)
        (show 0 ≤ -d by omega)
      simp only [Int.mul_one, Int.neg_mul_neg] at this
      omega
  unfold d at hd
  omega

variable {C w : Int}

def threshold (A : Block w (pureMin C w)) (b : Int) :=
  let M := pureMin C w + outMin C w b
  max (max (M-2*(w+b)+2) (M+(w-1)*C-w*w))
    (pureMin C b - C + score (A.q+C) A.r (vertex (A.q+C) w))

theorem budget_iff (A : Block w (pureMin C w)) (b J : Int) :
    Budget A b J ↔ threshold A b ≤ J := by
  have hw := A.hi
  have hr := A.lo
  unfold Budget threshold
  dsimp only
  constructor
  · rintro ⟨g, f, h⟩
    have t := h (vertex (A.q+C) w) (by unfold vertex; omega) (by unfold vertex; omega)
    have bound : pureMin C b - C + score (A.q+C) A.r (vertex (A.q+C) w) ≤ J := by
      simp only [ToggleBalance.high, score, Int.mul_add, Int.mul_sub, Int.sub_mul,
        Int.one_mul] at t ⊢
      omega
    omega
  · intro h
    refine ⟨by omega, by omega, ?_⟩
    intro a ha aw
    have t := optimal (A.q+C) A.r w a ha aw
    simp only [ToggleBalance.high, score, Int.mul_add, Int.mul_sub, Int.sub_mul,
      Int.one_mul] at t h ⊢
    omega

theorem rounded_iff (A : Block w (pureMin C w)) (b j : Int) :
    Budget A b (2*j) ↔ (threshold A b + 1)/2 ≤ j := by
  rw [budget_iff]
  omega

end ToggleAll

#print axioms ToggleAll.stability
#print axioms ToggleAll.budget_iff
#print axioms ToggleAll.rounded_iff
