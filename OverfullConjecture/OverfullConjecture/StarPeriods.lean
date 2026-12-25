module
public import OverfullConjecture.StarPooling

@[expose] public section
namespace OverfullConjecture.Quota.Star.CliquePlan

/-- A full block loses no rounding exactly when it can be peeled
off every larger batch. The supplied rate need not be reduced. -/
theorem period_iff {C : Nat → Nat} {u q : Nat} (hq : 0 < q)
    (H : ∀ j, C j = u*j/q) (d : Nat) :
    (∀ j, C (j+d) = C j + C d) ↔ q ∣ u*d := by
  constructor
  · intro h
    have rep (a : Nat) : C (d*a) = C d * a := by
      induction a with
      | zero => simp [H]
      | succ a ih => rw [Nat.mul_succ, h, ih, Nat.mul_succ]
    have e := rep q
    rw [H, ← Nat.mul_assoc, Nat.mul_div_cancel _ hq] at e
    exact ⟨C d, e.trans (Nat.mul_comm _ _)⟩
  · rintro ⟨a,ha⟩ j
    rw [H, H, H, Nat.mul_add, ha, Nat.mul_comm q a,
      Nat.add_mul_div_right _ _ hq, Nat.mul_div_cancel _ hq]

/-- Below the first kink only the row cap and the origin support matter. -/
theorem low_peak (k n m s : Nat) (hp : peak n (2^(k+1)) ≤ 2^(k+1)*2) :
    let p := peak n (2^(k+1))
    capacity k n m s = min (p*m) (p*s/(p+1)) := by
  rw [capacity_short]
  let r := 2^(k+1)
  let p := peak n r
  change p ≤ r*2 at hp
  change shortBound p r m s = min (p*m) (p*s/(p+1))
  have origin : segment p r m s 0 = p*s/(p+1) := by
    simp [segment, gain, Nat.min_eq_left hp]
  have bound (a : Nat) : p*s/(p+1) ≤ segment p r m s a ∨
      p*m ≤ segment p r m s a := by
    cases a with
    | zero => exact .inl (Nat.le_of_eq origin.symm)
    | succ a =>
      have sat (b : Nat) : gain p r (b+1) = p := by
        have le := Nat.le_trans hp (Nat.mul_le_mul_left r (show 2 ≤ b+1+1 by omega))
        simp [gain, Nat.min_eq_left le]
      right
      simp [segment, sat]
  have le : p*s/(p+1) ≤ s := by
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by omega), Nat.succ_mul, Nat.mul_succ,
      Nat.mul_comm s p]
    omega
  have h := bound (min 1 p)
  have g := bound (p/r-1)
  unfold shortBound
  rw [origin]
  omega


/-- The sharp family has a saturated first segment. -/
private theorem sharp_peak (r : Nat) : peak (r*2+2) r = r*2 := by
  have e : ((r*2+2)*r+r)/(r+1) = r*2 := by
    apply Nat.le_antisymm
    · rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by omega)]
      simp only [Nat.succ_mul, Nat.mul_succ, Nat.add_mul]
      omega
    · rw [Nat.le_div_iff_mul_le (by omega)]
      simp only [Nat.mul_succ, Nat.add_mul, Nat.two_mul]
      omega
  unfold peak
  rw [e]
  omega

theorem sharp_capacity (k j : Nat) :
    let p := 2^(k+1)*2
    capacity k (p+2) (2*j) ((p+2)*j) = p*(p+2)*j/(p+1) := by
  let p := 2^(k+1)*2
  dsimp only
  rw [low_peak k _ _ _ (by simp [sharp_peak]), sharp_peak, ← Nat.mul_assoc p (p+2)]
  apply Nat.min_eq_right
  have h : p*(p+2)*j ≤ p*(2*j)*(p+1) := by
    calc
      _ ≤ p*(2*(p+1))*j := Nat.mul_le_mul_right j (Nat.mul_le_mul_left p (by omega))
      _ = _ := by ac_rfl
  exact Nat.le_trans (Nat.div_le_div_right h) (by rw [Nat.mul_div_cancel _ (by omega)]; exact Nat.le_refl _)

theorem sharp_period (k d : Nat) :
    let p := 2^(k+1)*2
    let C := fun j => capacity k (p+2) (2*j) ((p+2)*j)
    (∀ j, C (j+d) = C j + C d) ↔ p+1 ∣ d := by
  let p := 2^(k+1)*2
  dsimp only
  rw [period_iff (q := p+1) (u := p*(p+2)) (by omega) (sharp_capacity k)]
  have e : p*(p+2)*d + d = (p+1)*((p+1)*d) := by
    rw [← Nat.mul_assoc (p+1), Nat.succ_mul, Nat.mul_succ, ← Nat.add_assoc, Nat.succ_mul]
  constructor
  · intro h
    exact (Nat.dvd_add_right h).mp ⟨_, e⟩
  · rintro ⟨a,ha⟩
    exact ⟨p*(p+2)*a, by rw [ha]; unfold p; ac_rfl⟩

end OverfullConjecture.Quota.Star.CliquePlan
