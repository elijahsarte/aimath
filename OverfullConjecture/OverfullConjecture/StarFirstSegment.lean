module
public import OverfullConjecture.StarPeriods

@[expose] public section
namespace OverfullConjecture.Quota.Star.CliquePlan

/-- Maximum score for a row spending one spare slot. -/
def firstGain (k n : Nat) :=
  gain (peak n (2^(k+1))) (2^(k+1)) 1

theorem capacity_first {k n m s : Nat} (h : s ≤ (firstGain k n + 1)*m) :
    capacity k n m s = firstGain k n*s/(firstGain k n+1) := by
  let g := firstGain k n
  let b := g*s/(g+1)
  have low : b*(g+1) ≤ g*s := Nat.div_mul_le_self _ _
  have high : g*s < (b+1)*(g+1) := (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self b)
  have bs : b ≤ s := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < g+1)
    rw [Nat.mul_add s, Nat.mul_one, Nat.mul_comm s g]
    omega
  have cm : s-b ≤ m := by
    suffices (s-b)*(g+1) < (m+1)*(g+1) from Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right this)
    change s ≤ (g+1)*m at h
    rw [Nat.sub_mul, Nat.mul_comm s, Nat.add_mul, Nat.one_mul, Nat.add_mul m, Nat.one_mul, Nat.mul_comm m]
    rw [Nat.add_mul, Nat.one_mul] at high
    omega
  apply Nat.le_antisymm
  · rw [capacity_short]
    exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (Nat.min_le_left _ _)
      (by simp [segment, gain, firstGain]))
  · change b ≤ _
    rw [← capacity_iff, balanced_iff (a := 0) cm (by omega)]
    change b ≤ gain _ _ 0 * _ + g*(s-b)
    rw [Nat.mul_sub g, Nat.mul_comm g b]
    rw [Nat.mul_add, Nat.mul_one] at low
    omega

/-- All additive periods in the first segment, including nonprimitive budgets. -/
theorem first_period_iff {k n m s : Nat} (h : s ≤ (firstGain k n + 1)*m) (t : Nat) :
    let C := fun j => capacity k n (m*j) (s*j)
    (∀ j, C (j+t) = C j + C t) ↔ firstGain k n + 1 ∣ s*t := by
  let g := firstGain k n
  have E (j : Nat) : capacity k n (m*j) (s*j) = (g*s)*j/(g+1) := by
    rw [capacity_first (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right j h),
      Nat.mul_assoc g]
  dsimp only
  simp only [E]
  rw [period_iff (C := fun i => g*s*i/(g+1)) (Nat.succ_pos g) (fun _ => rfl) t, Nat.mul_assoc]
  have d : g+1 ∣ g*(s*t) + s*t := by rw [← Nat.succ_mul]; exact Nat.dvd_mul_right _ _
  exact ⟨fun a => (Nat.dvd_add_right a).mp d, fun a => (Nat.dvd_add_left a).mp d⟩

/-- A single slot beyond any multiple of the first row width gives
maximal rounding loss throughout the first period. -/
theorem first_loss {k n m a : Nat} (ha : a < m) :
    let q := firstGain k n + 1
    let C := fun i => capacity k n (m*i) ((q*a+1)*i)
    ∀ j, 0 < j → j ≤ q → C j = C 1*j + (j-1) := by
  let g := firstGain k n
  let q := g+1
  let C := fun i => capacity k n (m*i) ((q*a+1)*i)
  have hq : 0 < q := Nat.succ_pos _
  have h : q*a+1 ≤ q*m := by
    have := Nat.mul_le_mul_left q ha
    rw [Nat.mul_succ] at this
    omega
  have score (i : Nat) (hi : 0 < i) (le : i ≤ q) : C i = g*a*i+(i-1) := by
    have E : C i = g*((q*a+1)*i)/q :=
      capacity_first (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right i h)
    have rem : g*i/q = i-1 := by
      have id : i*q = g*i+i := by rw [Nat.mul_comm]; exact Nat.succ_mul g i
      apply Nat.le_antisymm
      · apply Nat.le_of_lt_succ
        rw [Nat.div_lt_iff_lt_mul hq, Nat.succ_eq_add_one, Nat.sub_add_cancel hi]
        omega
      · rw [Nat.le_div_iff_mul_le hq, Nat.sub_mul, Nat.one_mul]
        omega
    rw [E, Nat.add_mul, Nat.one_mul, Nat.mul_add,
      show g*(q*a*i) = g*a*i*q by ac_rfl, Nat.add_comm,
      Nat.add_mul_div_right _ _ hq, rem, Nat.add_comm]
  dsimp only
  intro j hj le
  change C j = C 1*j + (j-1)
  rw [score j hj le, score 1 (by decide) hq]
  simp

end OverfullConjecture.Quota.Star.CliquePlan
