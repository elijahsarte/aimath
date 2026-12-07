import Pebbling
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-! An integer potential with separate coefficients for pairs and odd
remainders. Local constraints suffice for monotonicity under legal moves. -/

namespace Pebbling

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] [Fintype V]

private def parityValue (weight odd count : ℕ) : ℕ :=
  2 * weight * (count / 2) + odd * (count % 2)

def parityPotential (weight odd : V → ℕ) (C : Config V) : ℕ :=
  ∑ v, parityValue (weight v) (odd v) (C v)

private theorem value_add_two (w o n : ℕ) :
    parityValue w o (n + 2) = parityValue w o n + 2 * w := by
  have pair : (n + 2) / 2 = n / 2 + 1 := by omega
  have odd : (n + 2) % 2 = n % 2 := by omega
  simp only [parityValue, pair, odd, Nat.mul_add, Nat.mul_one]
  ac_rfl

private theorem value_add_one (w o n cost : ℕ) (h : o ≤ w) (budget : 2 * w ≤ cost + o) :
    parityValue w o (n + 1) ≤ parityValue w o n + cost := by
  by_cases even : n % 2 = 0
  · have pair : (n + 1) / 2 = n / 2 := by omega
    have odd : (n + 1) % 2 = 1 := by omega
    simp only [parityValue, pair, odd, even, Nat.mul_zero, Nat.mul_one, Nat.add_zero]
    omega
  · have pair : (n + 1) / 2 = n / 2 + 1 := by omega
    have odd : (n + 1) % 2 = 0 := by omega
    have oddN : n % 2 = 1 := by omega
    simp only [parityValue, pair, odd, oddN, Nat.mul_add, Nat.mul_zero, Nat.mul_one, Nat.add_zero]
    omega

private theorem potential_pile_two (weight odd : V → ℕ) (R : Config V) (x : V) :
    parityPotential weight odd (R + pile x 2) =
      parityPotential weight odd R + 2 * weight x := by
  unfold parityPotential
  calc
    _ = ∑ v, (parityValue (weight v) (odd v) (R v) + pile x (2 * weight x) v) := by
      apply sum_congr rfl
      intro v _
      by_cases hv : v = x
      · subst v
        simpa only [Pi.add_apply, pile, ite_true] using value_add_two (weight x) (odd x) (R x)
      · simp [pile, hv]
    _ = _ := by simp [sum_add_distrib, pile]

private theorem potential_pile_one (weight odd : V → ℕ) (R : Config V) (x y : V)
    (small : odd y ≤ weight y) (budget : 2 * weight y ≤ 2 * weight x + odd y) :
    parityPotential weight odd (R + pile y 1) ≤
      parityPotential weight odd R + 2 * weight x := by
  have bound (v : V) : parityValue (weight v) (odd v) ((R + pile y 1) v) ≤
      parityValue (weight v) (odd v) (R v) + pile y (2 * weight x) v := by
    by_cases hv : v = y
    · subst v
      simpa only [Pi.add_apply, pile, ite_true] using
        value_add_one (weight y) (odd y) (R y) (2 * weight x) small budget
    · simp [pile, hv]
  have total := sum_le_sum (s := (univ : Finset V)) (fun v _ => bound v)
  simpa [parityPotential, sum_add_distrib, pile] using total

/-- Removing a pair costs 2w at its source. Adding one at the destination
can increase its value by at most 2w - o. -/
theorem parityPotential_step {G : SimpleGraph V} (weight odd : V → ℕ)
    (small : ∀ v, odd v ≤ weight v)
    (edgeBound : ∀ {x y}, G.Adj x y → 2 * weight y ≤ 2 * weight x + odd y)
    {C D : Config V} (h : Step G C D) :
    parityPotential weight odd D ≤ parityPotential weight odd C := by
  cases h with
  | @move R x y edge =>
    rw [potential_pile_two]
    exact potential_pile_one weight odd R x y (small y) (edgeBound edge)

/-- The initial potential of a solvable placement is at least the weight
assigned to an odd pebble at the root. -/
theorem parityPotential_solvable {G : SimpleGraph V} (weight odd : V → ℕ)
    (small : ∀ v, odd v ≤ weight v)
    (edgeBound : ∀ {x y}, G.Adj x y → 2 * weight y ≤ 2 * weight x + odd y)
    {C : Config V} {r : V} (good : Solvable G C r) :
    odd r ≤ parityPotential weight odd C := by
  obtain ⟨R, moves⟩ := good
  have decrease {D E : Config V} (h : Moves G D E) :
      parityPotential weight odd E ≤ parityPotential weight odd D := by
    induction h with
    | refl => exact le_rfl
    | tail _ step ih => exact (parityPotential_step weight odd small edgeBound step).trans ih
  let n := (pile r 1 + R) r
  have pos : 0 < n := by simp [n, pile]
  have lower : odd r ≤ parityValue (weight r) (odd r) n := by
    by_cases pair : n / 2 = 0
    · have hn : n = 1 := by omega
      simp [hn, parityValue]
    · have atLeast := Nat.mul_le_mul_left (2 * weight r)
        (Nat.one_le_iff_ne_zero.mpr pair)
      simp only [Nat.mul_one] at atLeast
      exact (show odd r ≤ 2 * weight r by have := small r; omega).trans
        (atLeast.trans (Nat.le_add_right ..))
  exact lower.trans ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ r)).trans (decrease moves))

private def heightOdd (height : V → ℕ) (v : V) : ℕ :=
  if height v = 0 then 0 else 2 ^ height v

def roundedPotential (height : V → ℕ) (C : Config V) : ℕ :=
  parityPotential (fun v => 2 ^ height v) (heightOdd height) C

omit [DecidableEq V] [Fintype V] in
private theorem height_small (height : V → ℕ) (v : V) :
    heightOdd height v ≤ 2 ^ height v := by
  unfold heightOdd
  split
  · exact Nat.zero_le _
  · exact le_rfl

theorem roundedPotential_solvable {G : SimpleGraph V} (height : V → ℕ)
    (localBound : ∀ {x y}, G.Adj x y → height y ≤ height x + 1)
    {C : Config V} {r : V} (positive : 0 < height r) (good : Solvable G C r) :
    2 ^ height r ≤ roundedPotential height C := by
  have edgeBound {x y} (h : G.Adj x y) :
      2 * 2 ^ height y ≤ 2 * 2 ^ height x + heightOdd height y := by
    by_cases zero : height y = 0
    · have powPos : 0 < 2 ^ height x := Nat.pow_pos (by decide)
      simp only [heightOdd, zero, ite_true, Nat.pow_zero, Nat.mul_one, Nat.add_zero]
      omega
    · simp only [heightOdd, zero, ite_false]
      have le : 2 ^ height y ≤ 2 ^ (height x + 1) :=
        Nat.pow_le_pow_right (by decide) (localBound h)
      rw [Nat.pow_succ, Nat.mul_comm _ 2] at le
      omega
  have h := parityPotential_solvable (fun v => 2 ^ height v) (heightOdd height)
    (height_small height) edgeBound good
  simpa only [roundedPotential, heightOdd, Nat.ne_of_gt positive, ite_false] using h

/-- Two distinct height-zero vertices can obstruct the entire single-stack
bound by splitting its mass into two odd piles. -/
theorem split_outer_obstruction {G : SimpleGraph V} (height : V → ℕ)
    (localBound : ∀ {x y}, G.Adj x y → height y ≤ height x + 1)
    {a b r : V} (diff : a ≠ b) (zeroA : height a = 0) (zeroB : height b = 0)
    (positive : 0 < height r) :
    ¬ Solvable G (pile a (2 ^ height r - 1) + pile b 1) r := by
  intro good
  have lower := roundedPotential_solvable height localBound positive good
  have calcValue : roundedPotential height (pile a (2 ^ height r - 1) + pile b 1) =
      2 * ((2 ^ height r - 1) / 2) := by
    have eq (v : V) : parityValue (2 ^ height v) (heightOdd height v)
        ((pile a (2 ^ height r - 1) + pile b 1) v) =
        pile a (2 * ((2 ^ height r - 1) / 2)) v := by
      by_cases ha : v = a
      · subst v
        simp [pile, diff, zeroA, parityValue, heightOdd]
      · by_cases hb : v = b
        · subst v
          simp [pile, ha, zeroB, parityValue, heightOdd]
        · simp [pile, ha, hb, parityValue]
    unfold roundedPotential parityPotential
    calc
      _ = ∑ v, pile a (2 * ((2 ^ height r - 1) / 2)) v := sum_congr rfl (fun v _ => eq v)
      _ = _ := by simp [pile]
  rw [calcValue] at lower
  have powPos : 0 < 2 ^ height r := Nat.pow_pos (by decide)
  omega

omit [Fintype V] [DecidableEq V] in
/-- If every base vertex is height zero for a root of height d, a proper
retraction with edge contraction cannot preserve the bound of 2^d. -/
theorem proper_retraction_breaks_bound {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (s : V → W) (f : W → V)
    (sectionMap : Function.LeftInverse f s)
    (preserves : ∀ {x y}, H.Adj x y → f x = f y ∨ G.Adj (f x) (f y))
    (outside : ∃ w, ∀ v, s v ≠ w) (d : ℕ) (positive : 0 < d)
    (far : ∀ v, ∃ (r : V) (height : V → ℕ), height v = 0 ∧ height r = d ∧
      ∀ {x y}, G.Adj x y → height y ≤ height x + 1) :
    ¬ Sufficient H (2 ^ d) := by
  intro sufficient
  obtain ⟨w, fresh⟩ := outside
  obtain ⟨r, height, zero, top, lip⟩ := far (f w)
  let lift : W → ℕ := height ∘ f
  have edge : ∀ {x y}, H.Adj x y → lift y ≤ lift x + 1 := by
    intro x y adj
    rcases preserves adj with eq | h
    · have same : lift x = lift y := congrArg height eq
      omega
    · exact lip h
  have liftedTop : lift (s r) = d := by simpa [lift, sectionMap r] using top
  have problem := split_outer_obstruction lift edge (fresh (f w))
    (show lift (s (f w)) = 0 by simpa [lift, sectionMap (f w)] using zero)
    (show lift w = 0 from zero) (show 0 < lift (s r) by rwa [liftedTop])
  apply problem
  apply sufficient
  simp [liftedTop, sum_add_distrib, pile]
  have powPos : 0 < 2 ^ d := Nat.pow_pos (by decide)
  omega

/-- All marked height peaks can carry an extra singleton without increasing
the potential. Distance local maxima are an instance of such peaks. -/
theorem terminal_piles_lower_bound {G : SimpleGraph V} (height : V → ℕ)
    (peaks : Finset V) {a r : V} (ha : a ∈ peaks) (hr : r ∉ peaks) (zero : height a = 0)
    (positive : 0 < height r)
    (lip : ∀ {x y}, G.Adj x y → height y ≤ height x + 1)
    (peak : ∀ {x y}, G.Adj x y → y ∈ peaks → height y ≤ height x)
    (p : ℕ) (sufficient : Sufficient G p) : 2 ^ height r + peaks.card - 1 ≤ p := by
  classical
  let odd (v : V) := if v ∈ peaks then 0 else 2 ^ height v
  have small (v : V) : odd v ≤ 2 ^ height v := by
    dsimp [odd]
    split
    · exact Nat.zero_le _
    · exact le_rfl
  have edge {x y} (h : G.Adj x y) : 2 * 2 ^ height y ≤ 2 * 2 ^ height x + odd y := by
    by_cases marked : y ∈ peaks
    · simp only [odd, marked, ite_true, Nat.add_zero]
      exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) (peak h marked))
    · simp only [odd, marked, ite_false]
      have le : 2 ^ height y ≤ 2 ^ (height x + 1) := Nat.pow_le_pow_right (by decide) (lip h)
      rw [Nat.pow_succ, Nat.mul_comm _ 2] at le
      omega
  let extra := 2 ^ height r - 2
  let C : Config V := pile a extra + fun v => if v ∈ peaks then 1 else 0
  have mass : (∑ v, C v) = extra + peaks.card := by
    simp [C, pile, sum_add_distrib]
  have pow : 2 ≤ 2 ^ height r := by
    change 2 ^ 1 ≤ 2 ^ height r
    exact Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) (show 1 ≤ height r from positive)
  by_contra! tooSmall
  have initial : p ≤ ∑ v, C v := by
    rw [mass]
    dsimp [extra]
    omega
  have h := parityPotential_solvable _ odd small edge (sufficient C initial r)
  have calcValue : parityPotential (fun v => 2 ^ height v) odd C = 2 * ((extra + 1) / 2) := by
    have own (v : V) : parityValue (2 ^ height v) (odd v) (C v) =
        pile a (2 * ((extra + 1) / 2)) v := by
      by_cases he : v = a
      · subst v
        simp [C, odd, ha, pile, zero, parityValue]
      · by_cases marked : v ∈ peaks <;> simp [C, odd, he, marked, pile, parityValue]
    unfold parityPotential
    calc
      _ = ∑ v, pile a (2 * ((extra + 1) / 2)) v := sum_congr rfl (fun v _ => own v)
      _ = _ := by simp [pile]
  rw [calcValue] at h
  simp only [odd, hr, ite_false, extra] at h
  omega

private def cycleSixHeight (v x : Fin 6) : ℕ := min (x - v).val (v - x).val

private theorem cycleSixHeights :
    ∀ v : Fin 6, cycleSixHeight v v = 0 ∧ cycleSixHeight v (v + 3) = 3 ∧
      ∀ x y : Fin 6, (cycleGraph 6).Adj x y → cycleSixHeight v y ≤ cycleSixHeight v x + 1 := by
  decide

/-- No proper graph extension retracting onto the six-cycle, even with edge
contraction allowed, has a pebbling number of at most eight. -/
theorem six_cycle_proper_retraction {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) (s : Fin 6 → W) (f : W → Fin 6)
    (sectionMap : Function.LeftInverse f s)
    (preserves : ∀ {x y}, H.Adj x y → f x = f y ∨ (cycleGraph 6).Adj (f x) (f y))
    (outside : ∃ w, ∀ v, s v ≠ w) : ¬ Sufficient H 8 := by
  apply proper_retraction_breaks_bound (cycleGraph 6) H s f sectionMap preserves outside 3 (by decide)
  intro v
  obtain ⟨base, other, edges⟩ := cycleSixHeights v
  exact ⟨v + 3, cycleSixHeight v, base, other, fun h => edges _ _ h⟩

end Pebbling
