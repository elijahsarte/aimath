module
public import OverfullConjecture.StarFirstSegment

@[expose] public section
namespace OverfullConjecture.Quota.Star.CliquePlan

def horizon (k n : Nat) := min (peak n (2^(k+1))) (2^(k+1)*2) + 1

/-- Only the denominator bound of the left plan is needed. -/
theorem finite_dominance (k n m s l N M S : Nat) :
    let C := fun j => capacity k n (m*j) (s*j)
    let D := fun j => capacity l N (M*j) (S*j)
    (∀ j, C j ≤ D j) ↔ ∀ j, 0 < j → j ≤ horizon k n → C j ≤ D j := by
  obtain ⟨u,q,hq,bq,F⟩ := pooling_bounded k n m s
  obtain ⟨v,d,hd,_,G⟩ := pooling l N M S
  dsimp only
  refine ⟨fun h j _ _ => h j, fun h j => ?_⟩
  have rate := h q hq bq
  rw [F, G, Nat.mul_div_cancel _ hq, Nat.le_div_iff_mul_le hd] at rate
  rw [F, G, Nat.le_div_iff_mul_le hd]
  apply Nat.le_of_mul_le_mul_right _ hq
  calc
    _ = (u*j/q*q)*d := by ac_rfl
    _ ≤ u*j*d := Nat.mul_le_mul_right d (Nat.div_mul_le_self _ _)
    _ = u*d*j := by ac_rfl
    _ ≤ v*q*j := Nat.mul_le_mul_right j rate
    _ = _ := by ac_rfl

/-- Every positive sample maximizing score per copy recovers the whole sequence. -/
theorem recover_iff (k n m s t : Nat) (ht : 0 < t) :
    let C := fun j => capacity k n (m*j) (s*j)
    (∀ j, C j = C t*j/t) ↔ ∀ i, 0 < i → i ≤ horizon k n → C i*t ≤ C t*i := by
  dsimp only
  constructor
  · intro h i _ _
    exact (Nat.le_div_iff_mul_le ht).mp (Nat.le_of_eq (h i))
  · intro h j
    obtain ⟨u,q,hq,bq,F⟩ := pooling_bounded k n m s
    have r := h q hq bq
    rw [F, Nat.mul_div_cancel _ hq] at r
    let c := capacity k n (m*t) (s*t)
    have e : c*q = u*t := Nat.le_antisymm (by unfold c; rw [F]; exact Nat.div_mul_le_self _ _) r
    rw [F]
    change u*j/q = c*j/t
    have eq : u*j*t = c*j*q := by
      rw [Nat.mul_right_comm, ← e, Nat.mul_right_comm]
    apply Nat.le_antisymm
    · rw [Nat.le_div_iff_mul_le ht]
      apply Nat.le_of_mul_le_mul_right _ hq
      rw [Nat.mul_right_comm, ← eq]
      exact Nat.mul_le_mul_right t (Nat.div_mul_le_self _ _)
    · rw [Nat.le_div_iff_mul_le hq]
      apply Nat.le_of_mul_le_mul_right _ ht
      rw [Nat.mul_right_comm, eq]
      exact Nat.mul_le_mul_right q (Nat.div_mul_le_self _ _)

private theorem small_gain (k a : Nat) (ha : a ≤ 2^(k+1)*2) :
    firstGain k (a+1) = a := by
  let r := 2^(k+1)
  have e : peak (a+1) r = a := by
    unfold peak
    rw [Nat.add_sub_cancel, Nat.min_eq_left]
    rw [Nat.le_div_iff_mul_le (Nat.succ_pos _), Nat.mul_succ, Nat.succ_mul]
    change a ≤ r*2 at ha
    omega
  change gain (peak (a+1) r) r 1 = a
  rw [e]
  simp [gain, Nat.min_eq_left ha, r]

/-- Equal budgets on adjacent clique sizes first separate at the last sample. -/
theorem recovery_sharp (k j : Nat) :
    let p := 2^(k+1)*2
    capacity k (p+1) j (p*j) = capacity k p j (p*j) + j/(p+1) := by
  let p := 2^(k+1)*2
  have hp : 0 < p := Nat.mul_pos (Nat.pow_pos (by decide)) (by decide)
  have a : firstGain k (p+1) = p := small_gain k p (Nat.le_refl _)
  have b : firstGain k p = p-1 := by
    have := small_gain k (p-1) (by change p-1 ≤ p; omega)
    rwa [Nat.sub_add_cancel hp] at this
  change capacity k (p+1) j (p*j) = capacity k p j (p*j) + j/(p+1)
  rw [capacity_first (by rw [a]; exact Nat.mul_le_mul_right j (by omega)), a,
      capacity_first (by rw [b, Nat.sub_add_cancel hp]; exact Nat.le_refl _), b, Nat.sub_add_cancel hp,
      Nat.mul_left_comm (p-1) p j, Nat.mul_div_cancel_left _ hp]
  have e : p*p = 1+(p-1)*(p+1) := by
    rw [Nat.mul_succ, Nat.sub_mul, Nat.one_mul]
    have := Nat.mul_le_mul_right p hp
    rw [Nat.one_mul] at this
    omega
  rw [← Nat.mul_assoc, e, Nat.add_mul, Nat.one_mul, Nat.mul_right_comm (p-1),
      Nat.add_mul_div_right _ _ (Nat.succ_pos _), Nat.add_comm]

/-- A reversed comparison forces the sample into the initial square. -/
private theorem collision_bound {u v q d j p : Nat}
    (hq : 0 < q) (hd : 0 < d) (bq : q ≤ p+1) (bd : d ≤ p+1)
    (rate : v*q < u*d) (sample : u*j/q ≤ v*j/d) : j ≤ p*p := by
  have low := Nat.mul_le_mul_right d sample
  have L := Nat.le_trans low (Nat.div_mul_le_self (v*j) d)
  have rem := Nat.mod_lt (u*j) hq
  by_cases e : q = d
  · subst d
    have uv := Nat.lt_of_mul_lt_mul_right rate
    have h := Nat.mul_le_mul_right j uv
    rw [Nat.succ_mul] at h
    have := Nat.div_add_mod (u*j) q
    rw [Nat.mul_comm q] at this
    have jp : j ≤ p := by omega
    exact Nat.le_trans jp (Nat.le_mul_self _)
  have B : (q-1)*d ≤ p*p := by
    by_cases a : d ≤ p
    · exact Nat.mul_le_mul (by omega) a
    have s : q ≤ p := by omega
    have t := Nat.mul_le_mul (Nat.sub_le_sub_right s 1) bd
    apply Nat.le_trans t
    rw [Nat.mul_succ, Nat.sub_mul, Nat.one_mul]
    have := Nat.le_mul_self p
    omega
  have A := Nat.mul_le_mul_right j rate
  rw [Nat.succ_mul, Nat.mul_right_comm v, Nat.mul_right_comm u] at A
  have T := Nat.mul_le_mul_right q L
  rw [Nat.mul_right_comm] at T
  have E := congrArg (fun x => x*d) (Nat.div_add_mod (u*j) q)
  rw [Nat.add_mul, Nat.mul_comm q] at E
  have R := Nat.mul_le_mul_right d (show u*j%q ≤ q-1 by omega)
  omega

/-- A single late comparison decides dominance for all batch sizes. -/
theorem late_dominance (k n m s l N M S p t : Nat)
    (left : horizon k n ≤ p+1) (right : horizon l N ≤ p+1) (late : p*p < t) :
    let C := fun j => capacity k n (m*j) (s*j)
    let D := fun j => capacity l N (M*j) (S*j)
    (∀ j, C j ≤ D j) ↔ C t ≤ D t := by
  obtain ⟨u,q,hq,bq,F⟩ := pooling_bounded k n m s
  obtain ⟨v,d,hd,bd,G⟩ := pooling_bounded l N M S
  dsimp only
  refine ⟨fun h => h t, fun h j => ?_⟩
  rw [F, G] at h
  have rate : u*d ≤ v*q := by
    apply Nat.le_of_not_lt
    intro bad
    exact Nat.not_le_of_lt late (collision_bound hq hd (Nat.le_trans bq left)
      (Nat.le_trans bd right) bad h)
  rw [F, G, Nat.le_div_iff_mul_le hd]
  apply Nat.le_of_mul_le_mul_right _ hq
  calc
    _ = (u*j/q*q)*d := by ac_rfl
    _ ≤ u*j*d := Nat.mul_le_mul_right d (Nat.div_mul_le_self _ _)
    _ = u*d*j := by ac_rfl
    _ ≤ v*q*j := Nat.mul_le_mul_right j rate
    _ = _ := by ac_rfl

/-- With one slot per row, adjacent cliques tie at the square despite
a strict advantage for the larger clique at batch p+1. -/
theorem late_sharp (k p : Nat) (hp : 0 < p) (bound : p ≤ 2^(k+1)*2) :
    capacity k (p+1) (p*p) (p*p) = capacity k p (p*p) (p*p) ∧
    capacity k p (p+1) (p+1) < capacity k (p+1) (p+1) (p+1) := by
  have unit (n j : Nat) : capacity k n j j = firstGain k n*j/(firstGain k n+1) :=
    capacity_first (by rw [Nat.succ_mul]; omega)
  have b := small_gain k (p-1) (by omega)
  rw [Nat.sub_add_cancel hp] at b
  simp only [unit, small_gain k p bound, b, Nat.sub_add_cancel hp]
  have e : p*p = 1+(p-1)*(p+1) := by
    rw [Nat.mul_succ, Nat.sub_mul, Nat.one_mul]
    have := Nat.le_mul_self p
    omega
  constructor
  · rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_div_cancel _ hp, e,
      Nat.add_mul, Nat.one_mul, Nat.mul_right_comm (p-1),
      Nat.add_mul_div_right _ _ (Nat.succ_pos _), Nat.div_eq_of_lt (Nat.lt_succ_self _),
      Nat.zero_add]
  · rw [Nat.mul_div_cancel _ (Nat.succ_pos _), Nat.div_lt_iff_lt_mul hp]
    omega

end OverfullConjecture.Quota.Star.CliquePlan
