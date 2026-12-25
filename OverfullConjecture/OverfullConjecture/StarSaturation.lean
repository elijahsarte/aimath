module
public import OverfullConjecture.StarCapacity

@[expose] public section
namespace OverfullConjecture.Quota.Star
namespace CliquePlan

variable {k j n m b s : Nat}

/-- Increasing rank preserves the very same numerical row data. -/
theorem liftRank (plan : CliquePlan k n m b s) (le : k ≤ j) :
    CliquePlan j n m b s := by
  induction plan with
  | nil => exact .nil
  | @cons m b z v w hw hv _ ih =>
    refine .cons hw (fun pos => ?_) ih
    obtain ⟨lo, h⟩ := hv pos
    refine ⟨lo, ?_⟩
    have inc : 2^(k+1) ≤ 2^(j+1) := Nat.pow_le_pow_right (by decide) (by omega)
    have extra := Nat.mul_le_mul_right (2^(j+1)-2^(k+1)) (show v-1 ≤ w by omega)
    rw [Nat.mul_sub, Nat.mul_sub] at extra
    rw [Nat.mul_succ] at h ⊢
    have := Nat.mul_le_mul_left (v-1) inc
    have := Nat.mul_le_mul_left w inc
    omega

/-- Count only positive rows. Each consumes a spare slot. -/
theorem positive_count (plan : CliquePlan k n m b s) :
    ∃ c ≤ m, b+c ≤ s ∧ b ≤ (n-1)*c := by
  induction plan with
  | nil => exact ⟨0, by simp⟩
  | @cons m b z v w hw hv _ ih =>
    obtain ⟨c, hc, hz, hb⟩ := ih
    by_cases pos : 0 < v
    · have := (hv pos).1
      refine ⟨c+1, by omega, by omega, ?_⟩
      rw [Nat.mul_succ]
      omega
    exact ⟨c, by omega, by omega, by omega⟩

private theorem full_gain {r : Nat} (sat : n-1 ≤ r+r) :
    gain (peak n r) r 1 = n-1 := by
  have h : n-1 ≤ (n*r+r)/(r+1) := by
    rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_succ]
    cases n with
    | zero => simp
    | succ n => rw [Nat.succ_mul n r]; simp only [Nat.add_one_sub_one] at *; omega
  simp [gain, peak, Nat.min_eq_left h, Nat.mul_succ, Nat.min_eq_left sat]

theorem saturated_iff (sat : n-1 ≤ 2^(k+1)+2^(k+1)) :
    (∃ l ≤ m, ∃ w ≤ s, CliquePlan k n l b w) ↔
    b ≤ (n-1)*min m (s-b) := by
  constructor
  · rintro ⟨l, hl, w, hw, plan⟩
    obtain ⟨c, hc, hz, hb⟩ := plan.positive_count
    exact Nat.le_trans hb (Nat.mul_le_mul_left _ (by omega))
  · intro h
    let c := min m (s-b)
    have hs : b+c ≤ s := by
      by_cases le : b ≤ s
      · unfold c; omega
      simp [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge le)] at h
      omega
    have test := balanced_iff (k := k) (n := n) (b := b) (a := 0)
      (s := b+c) (show c ≤ m from Nat.min_le_left _ _) (by simp)
    simp only [Nat.zero_add, full_gain sat] at test
    obtain ⟨l, hl, w, hw, plan⟩ := test.mpr (by simpa [gain, c] using h)
    exact ⟨l, hl, w, Nat.le_trans hw hs, plan⟩

/-- One full row detects failure of the universal threshold. -/
theorem saturation_threshold (hn : 2 ≤ n) :
    (∀ m s b, (∃ l ≤ m, ∃ w ≤ s, CliquePlan k n l b w) ↔
      b ≤ (n-1)*min m (s-b)) ↔ n-1 ≤ 2^(k+1)+2^(k+1) := by
  refine ⟨fun all => ?_, fun sat _ _ _ => saturated_iff sat⟩
  have plan := (all 1 n (n-1)).mpr (by
    rw [show min 1 (n-(n-1)) = 1 by omega, Nat.mul_one]; exact Nat.le_refl _)
  have h := (balanced_iff (a := 1) (c := 0) (m := 1) (by decide)
    (b := n-1) (s := n) (by omega)).mp plan
  simp only [gain, Nat.one_ne_zero, ite_false, Nat.sub_zero,
    Nat.mul_zero, Nat.add_zero, Nat.mul_succ] at h
  omega

end CliquePlan

theorem Ranked.saturated_iff {I : Type} [DecidableEq I] {pool : List I}
    {ms : List (List I)} (k m d b : Nat) (nd : pool.Nodup)
    (lo : 2 ≤ pool.length) (rob : Robust pool ms)
    (pairs : ∀ i ∈ pool, ∀ j ∈ pool, i ≠ j → [i,j] ∈ ms ∨ [j,i] ∈ ms)
    (sat : pool.length-1 ≤ 2^(k+1)+2^(k+1)) :
    (∃ rows : List ((I → Bool) × Nat), rows.length ≤ m ∧
      (rows.map Prod.snd).sum = b ∧
      (∀ x ∈ rows, Ranked pool ms (k+1) x.1 x.2) ∧
      ∀ i ∈ pool, (rows.filter fun x => x.1 i).length ≤ d) ↔
    b ≤ (pool.length-1)*min m (pool.length*d-b) :=
  (Ranked.clique_plan_iff k m d b nd lo rob pairs).trans
    (CliquePlan.saturated_iff sat)

end OverfullConjecture.Quota.Star
