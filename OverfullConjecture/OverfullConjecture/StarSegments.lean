module
public import OverfullConjecture.StarCapacity

@[expose] public section
namespace OverfullConjecture.Quota.Star.CliquePlan

def shortBound (p r m s : Nat) :=
  min (min s (p*m)) (min (segment p r m s 0)
    (min (segment p r m s (min 1 p)) (segment p r m s (p/r-1))))

private theorem linear {p r a : Nat} (ha : 0 < a) (h : r*(a+1+1) ≤ p)
    (m s : Nat) : segment p r m s a = (r*m+r*s)/(r+1) := by
  have le : r*(a+1) ≤ p := Nat.le_trans (Nat.mul_le_mul_left r (by omega)) h
  simp only [segment, gain, ite_eq_right (Nat.ne_of_gt ha), Nat.succ_ne_zero,
    ite_false, Nat.min_eq_right h, Nat.min_eq_right le]
  simp only [Nat.mul_succ,
    Nat.add_sub_cancel_left]

theorem envelope_short (p r m s : Nat) (hr : 0 < r) :
    envelope p r m s (p+1) = shortBound p r m s := by
  have spec (l b : Nat) : b ≤ envelope p r m s l ↔
      b ≤ min s (p*m) ∧ ∀ a < l, b ≤ segment p r m s a := by
    induction l with
    | zero => simp [envelope]
    | succ l ih =>
      rw [envelope, Nat.le_min, ih]
      constructor
      · rintro ⟨⟨h,f⟩,g⟩
        refine ⟨h,fun a ha => ?_⟩
        by_cases e : a = l
        · exact e ▸ g
        exact f a (by omega)
      · rintro ⟨h,f⟩
        exact ⟨⟨h,fun a ha => f a (by omega)⟩,f l (by omega)⟩
  have div := Nat.div_le_self p r
  unfold shortBound
  apply Nat.le_antisymm
  · obtain ⟨h,f⟩ := (spec (p+1) _).mp (Nat.le_refl _)
    exact Nat.le_min.mpr ⟨h, Nat.le_min.mpr ⟨f 0 (by omega),
      Nat.le_min.mpr ⟨f _ (by omega), f _ (by omega)⟩⟩⟩
  rw [spec]
  refine ⟨Nat.min_le_left _ _, fun a _ => ?_⟩
  by_cases z : a = 0
  · subst a
    omega
  by_cases sat : p ≤ r*(a+1)
  · have h := Nat.le_trans sat (Nat.mul_le_mul_left r (Nat.le_succ (a+1)))
    simp only [segment, gain, ite_eq_right z, Nat.succ_ne_zero, ite_false,
      Nat.min_eq_left sat, Nat.min_eq_left h, Nat.sub_self, Nat.zero_mul,
      Nat.sub_zero, Nat.add_zero, Nat.zero_add, Nat.div_one]
    omega
  by_cases low : r*(a+1+1) ≤ p
  · have hp : 1 ≤ p := by omega
    have h : r*(1+1+1) ≤ p := Nat.le_trans (Nat.mul_le_mul_left r (by omega)) low
    rw [Nat.min_eq_left hp, linear (by decide) h, linear (by omega) low]
    omega
  have hi : ¬ a+1+1 ≤ p/r := by
    rw [Nat.le_div_iff_mul_le hr, Nat.mul_comm]
    exact low
  have lo : a+1 ≤ p/r := by
    rw [Nat.le_div_iff_mul_le hr, Nat.mul_comm]
    omega
  rw [show p/r-1 = a by omega]
  omega

/-- Evaluate the exact ranked clique maximum without scanning the peak. -/
theorem capacity_short (k n m s : Nat) :
    capacity k n m s =
      let r := 2^(k+1)
      shortBound (peak n r) r m s :=
  envelope_short _ _ _ _ (Nat.pow_pos (by decide))

def required (p r m b a : Nat) :=
  let g := gain p r a
  let t := gain p r (a+1) - g
  (b*(t+1) - (g-t*a)*m + (t-1))/t

private theorem invert (p r m b s a : Nat) (hr : 0 < r) (hb : b ≤ p*m) :
    b ≤ segment p r m s a ↔ required p r m b a ≤ s := by
  let g := gain p r a
  let t := gain p r (a+1) - g
  change b ≤ ((g-t*a)*m+t*s)/(t+1) ↔ (b*(t+1)-(g-t*a)*m+(t-1))/t ≤ s
  rw [Nat.le_div_iff_mul_le (by omega)]
  by_cases ht : t = 0
  · have eq : g = p := by
      have h : gain p r (a+1) ≤ g := Nat.sub_eq_zero_iff_le.mp ht
      unfold g gain at *
      rw [ite_eq_right (Nat.succ_ne_zero a), Nat.mul_succ] at h
      split at h <;> split <;> omega
    simp [ht, eq, hb]
  rw [← Nat.lt_succ_iff (n := s), Nat.div_lt_iff_lt_mul (by omega), Nat.succ_mul, Nat.mul_comm s t]
  omega

def minimumSlots (p r m b : Nat) :=
  max b (max (required p r m b 0)
    (max (required p r m b (min 1 p)) (required p r m b (p/r-1))))

theorem minimumSlots_iff {k n m b s : Nat} :
    (∃ l ≤ m, ∃ w ≤ s, CliquePlan k n l b w) ↔
    let r := 2^(k+1)
    let p := peak n r
    b ≤ p*m ∧ minimumSlots p r m b ≤ s := by
  rw [capacity_iff, capacity_short]
  let r := 2^(k+1)
  let p := peak n r
  change b ≤ shortBound p r m s ↔ b ≤ p*m ∧ minimumSlots p r m b ≤ s
  unfold shortBound minimumSlots
  by_cases hb : b ≤ p*m
  · have hr : 0 < r := Nat.pow_pos (by decide)
    simp only [Nat.le_min, Nat.max_le, invert p r m b s _ hr hb]
    omega
  omega

end OverfullConjecture.Quota.Star.CliquePlan
