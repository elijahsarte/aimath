import Potential
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Common-threshold dyadic rounding preserves multiplicative edge constraints
and witnesses strict separation of nonnegative linear forms. -/

namespace Pebbling
open Finset

private theorem bin_exists (w : ℕ) (hw : 0 < w) :
    ∃ k : ℕ, 2^k ≤ w ∧ w < 2^(k+1) := by
  induction w with
  | zero => omega
  | succ w ih =>
    by_cases h : w = 0
    · exact ⟨0, by simp [h]⟩
    obtain ⟨k, hk, hl⟩ := ih (by omega)
    by_cases e : w + 1 = 2^(k+1)
    · exact ⟨k+1, by omega, by rw [pow_succ _ (k+1)]; omega⟩
    exact ⟨k, by omega, by omega⟩

private theorem threshold_exists (N j w : ℕ) (_pos : 0 < N) :
    ∃ k : ℕ, N*w ≤ (N+j)*2^k := by
  obtain ⟨k, _, h⟩ := bin_exists (w+1) (by omega)
  exact ⟨k+1, Nat.mul_le_mul (by omega) (by omega)⟩

noncomputable def dyadicHeight (N j w : ℕ) :=
  if h : 0 < N then Nat.find (threshold_exists N j w h) else 0

theorem dyadic_le_iff {N : ℕ} (pos : 0 < N) (j w k : ℕ) :
    dyadicHeight N j w ≤ k ↔ N*w ≤ (N+j)*2^k := by
  rw [dyadicHeight, dite_eq_left pos]
  exact ⟨fun h => (Nat.find_spec (threshold_exists N j w pos)).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)),
    Nat.find_min' (threshold_exists N j w pos)⟩

theorem dyadic_lip {N : ℕ} (pos : 0 < N) (j x y : ℕ) (h : y ≤ 2*x) :
    dyadicHeight N j y ≤ dyadicHeight N j x + 1 := by
  have b := (dyadic_le_iff pos j x _).mp le_rfl
  rw [dyadic_le_iff pos, pow_succ, ← Nat.mul_assoc]
  exact (Nat.mul_le_mul_left N h).trans (by rw [Nat.mul_comm 2, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ b)

private theorem dyadic_bin {N w k m : ℕ} (pos : 0 < N) (fac : N = 2^k*m)
    (lo : 2^k ≤ w) (hi : w < 2^(k+1)) (j : ℕ) (hj : j < N) :
    2^dyadicHeight N j w = 2^k + if j < (w-2^k)*m then 2^k else 0 := by
  have lower : k ≤ dyadicHeight N j w := by
    by_contra! bad
    have e := (dyadic_le_iff pos j w _).mp le_rfl
    have a := Nat.pow_le_pow_right (n := 2) (by decide) (show dyadicHeight N j w + 1 ≤ k by omega)
    rw [pow_succ] at a
    have b := Nat.mul_le_mul_left N (a.trans lo)
    rw [← Nat.mul_assoc, Nat.mul_right_comm] at b
    have c := Nat.mul_lt_mul_of_pos_right (show N+j < N*2 by omega)
      (show 0 < 2^dyadicHeight N j w by exact Nat.pow_pos (by decide))
    omega
  have upper : dyadicHeight N j w ≤ k+1 :=
    (dyadic_le_iff pos j w _).mpr (Nat.mul_le_mul (by omega) hi.le)
  have cut : dyadicHeight N j w ≤ k ↔ (w-2^k)*m ≤ j := by
    rw [dyadic_le_iff pos, Nat.add_mul, ← Nat.sub_le_iff_le_add', ← Nat.mul_sub]
    rw [fac, Nat.mul_comm _ (w-2^k), ← Nat.mul_assoc, Nat.mul_right_comm (w-2^k)]
    exact Nat.mul_le_mul_right_iff (Nat.pow_pos (by decide))
  split
  · rw [show dyadicHeight N j w = k+1 by omega, pow_succ]; omega
  · rw [show dyadicHeight N j w = k by omega, Nat.add_zero]


/-- Every weight is the exact mean of its common-threshold values. -/
theorem dyadic_sum {w K : ℕ} (hw : 0 < w) (bound : w ≤ 2^K) :
    ∑ j ∈ range (2^K), 2^dyadicHeight (2^K) j w = 2^K*w := by
  obtain ⟨k, lo, hi⟩ := bin_exists w hw
  have hk : k ≤ K := by
    by_contra! bad
    have h : 2^(K+1) ≤ (2:ℕ)^k := Nat.pow_le_pow_right (by decide) bad
    rw [pow_succ] at h
    omega
  let m := 2^(K-k)
  have fac : 2^K = 2^k*m := by rw [show m = 2^(K-k) from rfl, ← pow_add, Nat.add_sub_of_le hk]
  let t := (w-2^k)*m
  have ht : t ≤ 2^K := by
    rw [fac]
    rw [pow_succ] at hi
    exact Nat.mul_le_mul_right _ (by omega)
  have eq : (range (2^K)).filter (fun j => j < t) = range t := by
    ext j
    simp only [mem_filter, mem_range]
    omega
  have e := sum_congr (s₁ := range (2^K)) rfl
    (fun j hj => dyadic_bin (Nat.pow_pos (by decide)) fac lo hi j (mem_range.mp hj))
  rw [e, sum_add_distrib, ← sum_filter, eq, sum_const, sum_const, card_range,
    card_range]
  change 2^K * 2^k + t * 2^k = _
  have h : t * 2^k = 2^K * (w-2^k) := by
    unfold t
    rw [Nat.mul_comm _ (2^k), ← Nat.mul_assoc, Nat.mul_right_comm, ← fac]
  rw [h, ← Nat.mul_add, Nat.add_sub_of_le lo]

variable {V : Type*} [Fintype V]

private theorem dyadic_linear {K : ℕ} (w a : V → ℕ)
    (hw : ∀ v, 0 < w v) (bound : ∀ v, w v ≤ 2^K) :
    (∑ j ∈ range (2^K), ∑ v, 2^dyadicHeight (2^K) j (w v) * a v) =
      2^K * ∑ v, w v * a v := by
  rw [sum_comm, Finset.mul_sum]
  exact sum_congr rfl fun v _ => by
    rw [← Finset.sum_mul, dyadic_sum (hw v) (bound v), Nat.mul_assoc]

/-- A strict linear gap survives at a common threshold. For parity
potentials use closed neighborhood minima for x, pile weights for y,
twice the odd remainders for a and twice the ceiling halves for b. -/
theorem dyadic_gap {K : ℕ} (x y a b : V → ℕ) (r : V)
    (pos : ∀ v, 0 < x v) (le : ∀ v, x v ≤ y v) (bound : ∀ v, y v ≤ 2^K)
    (gap : (∑ v, y v * b v) < y r + ∑ v, x v * a v) :
    ∃ j < 2^K, (∑ v, 2^dyadicHeight (2^K) j (y v) * b v) <
      2^dyadicHeight (2^K) j (y r) + ∑ v, 2^dyadicHeight (2^K) j (x v) * a v := by
  by_contra! bad
  have yp (v : V) := lt_of_lt_of_le (pos v) (le v)
  have total := sum_le_sum (s := range (2^K)) (fun j hj => bad j (mem_range.mp hj))
  rw [sum_add_distrib, dyadic_sum (yp r) (bound r),
    dyadic_linear x a pos (fun v => (le v).trans (bound v)),
    dyadic_linear y b yp bound, ← Nat.mul_add] at total
  exact (Nat.not_le_of_gt (Nat.mul_lt_mul_of_pos_left gap (Nat.pow_pos (by decide)))) total


/-- A strict parity gap pays for each pebble except possibly one
at each vertex whose height equals its neighborhood minimum. -/
theorem dyadic_active_bound [DecidableEq V] (h low C : V → ℕ) (r : V) (empty : C r = 0)
    (hle : ∀ v, low v ≤ h v)
    (gap : (∑ v, 2^h v * (2 * ((C v + 1) / 2))) <
      2^h r + ∑ v, 2^low v * (2 * (C v % 2))) :
    (∑ v, C v) + (univ.filter fun v => low v < h v ∨ v = r).card <
      Fintype.card V + 2^h r := by
  have point (v : V) :
      C v + (if low v < h v ∨ v = r then 1 else 0) + 2^low v * (2 * (C v % 2)) ≤
      1 + 2^h v * (2 * ((C v + 1) / 2)) := by
    have pos : 0 < (2:ℕ)^h v := Nat.pow_pos (by decide)
    have base := Nat.mul_le_mul_right (2 * (C v / 2)) pos
    rw [Nat.one_mul] at base
    rw [show 2 * ((C v + 1) / 2) = 2 * (C v / 2) + 2 * (C v % 2) by omega,
      Nat.mul_add]
    split
    next alt =>
      rcases alt with lt | e
      case inr => subst v; simp [empty]
      have twice : 2^(low v + 1) ≤ (2:ℕ)^h v := Nat.pow_le_pow_right (by decide) lt
      rw [pow_succ] at twice
      rcases show C v % 2 = 0 ∨ C v % 2 = 1 by omega with e | e <;>
        rw [e] <;> simp only [Nat.mul_zero, Nat.mul_one] <;> omega
    next ge =>
      rw [show low v = h v by have := hle v; omega]
      omega
  have total := sum_le_sum (s := univ) (fun v _ => point v)
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← sum_filter] at total
  simp at total
  omega

theorem dyadic_mono {N : ℕ} (pos : 0 < N) (j : ℕ) {x y : ℕ} (xy : x ≤ y) :
    dyadicHeight N j x ≤ dyadicHeight N j y :=
  (dyadic_le_iff pos j x _).mpr
    ((Nat.mul_le_mul_left N xy).trans ((dyadic_le_iff pos j y _).mp le_rfl))

/-- A cut lower bound on all normalized heights excludes every positive
integer linear parity gap at the specified mass. -/
theorem no_gap_of_height_cuts [DecidableEq V] {K p : ℕ} (E : V → V → Prop) (r : V)
    (cuts : ∀ h low : V → ℕ, (∃ z, h z = 0) →
      (∀ v, low v ≤ h v) → (∀ v, h v ≤ low v + 1) →
      (∀ u v, E u v → low u ≤ h v) →
      Fintype.card V + 2^h r ≤ p + (univ.filter fun v => low v < h v ∨ v = r).card)
    (x y C : V → ℕ) (pos : ∀ v, 0 < x v) (le : ∀ v, x v ≤ y v)
    (bound : ∀ v, y v ≤ 2^K) (twice : ∀ v, y v ≤ 2*x v)
    (edge : ∀ u v, E u v → x u ≤ y v) (mass : p ≤ ∑ v, C v) (empty : C r = 0) :
    y r + (∑ v, x v * (2 * (C v % 2))) ≤
      ∑ v, y v * (2 * ((C v + 1) / 2)) := by
  by_contra! gap
  obtain ⟨j, _, good⟩ := dyadic_gap x y (fun v => 2 * (C v % 2))
    (fun v => 2 * ((C v + 1) / 2)) r pos le bound gap
  let H v := dyadicHeight (2^K) j (y v)
  let L v := dyadicHeight (2^K) j (x v)
  have pn : 0 < (2:ℕ)^K := Nat.pow_pos (by decide)
  obtain ⟨z, _, hz⟩ := exists_min_image univ H ⟨r, mem_univ _⟩
  let m := H z
  let h v := H v - m
  let l v := L v - m
  have hl (v : V) : l v ≤ h v :=
    Nat.sub_le_sub_right (dyadic_mono pn j (le v)) _
  have step (v : V) : h v ≤ l v + 1 := by
    have a : H v ≤ L v + 1 := dyadic_lip pn j _ _ (twice v)
    unfold h l
    omega
  have cross (u v : V) (e : E u v) : l u ≤ h v :=
    Nat.sub_le_sub_right (dyadic_mono pn j (edge u v e)) _
  have cap := cuts h l ⟨z, Nat.sub_self _⟩ hl step cross
  have eq (v : V) : 2^m * 2^h v = (2:ℕ)^H v := by
    rw [← pow_add, Nat.add_sub_of_le (hz v (mem_univ _))]
  have more (v : V) : (2:ℕ)^L v ≤ 2^m * 2^l v := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (show L v ≤ m + l v by unfold l; omega)
  have normalized : (∑ v, 2^h v * (2 * ((C v + 1) / 2))) <
      2^h r + ∑ v, 2^l v * (2 * (C v % 2)) := by
    apply (Nat.mul_lt_mul_left (show 0 < (2:ℕ)^m from Nat.pow_pos (by decide))).mp
    rw [Nat.mul_add, Finset.mul_sum, Finset.mul_sum, eq]
    have rewriteH (v : V) (b : ℕ) : 2^m * (2^h v * b) = 2^H v * b := by
      rw [← Nat.mul_assoc, eq]
    simp only [rewriteH]
    refine lt_of_lt_of_le good (Nat.add_le_add_left ?_ _)
    apply sum_le_sum
    intro v _
    rw [← Nat.mul_assoc (2^m) (2^l v)]
    exact Nat.mul_le_mul_right _ (more v)
  have a := dyadic_active_bound h l C r empty hl normalized
  omega

/-- Under the finite height-cut inequalities every placement of the
specified size passes the parity potential test, even with odd coefficients
chosen separately at every vertex. -/
theorem parity_of_height_cuts [DecidableEq V] {p : ℕ} (G : SimpleGraph V) (r : V)
    (cuts : ∀ h low : V → ℕ, (∃ z, h z = 0) →
      (∀ v, low v ≤ h v) → (∀ v, h v ≤ low v + 1) →
      (∀ u v, G.Adj u v → low u ≤ h v) →
      Fintype.card V + 2^h r ≤ p + (univ.filter fun v => low v < h v ∨ v = r).card)
    (w odd C : V → ℕ) (positive : ∀ v, 0 < w v) (small : ∀ v, odd v ≤ w v)
    (edge : ∀ {x y}, G.Adj x y → 2 * w y ≤ 2 * w x + odd y)
    (mass : p ≤ ∑ v, C v) (empty : C r = 0) :
    odd r ≤ parityPotential w odd C := by
  let x v := w v - odd v / 2
  obtain ⟨k, _, high⟩ := bin_exists ((∑ v, w v) + 1) (by omega)
  have bound (v : V) : w v ≤ 2^(k+1) :=
    (single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_univ v)).trans
      (by omega)
  have good := no_gap_of_height_cuts G.Adj r cuts x w C
    (fun v => by unfold x; have := positive v; have := small v; omega)
    (fun v => Nat.sub_le _ _) bound
    (fun v => by unfold x; have := small v; omega)
    (fun u v e => by unfold x; have := edge e.symm; omega) mass empty
  have point (v : V) :
      w v * (2 * ((C v + 1) / 2)) ≤
      2 * w v * (C v / 2) + odd v * (C v % 2) + x v * (2 * (C v % 2)) := by
    rw [show 2 * ((C v + 1) / 2) = 2 * (C v / 2) + 2 * (C v % 2) by omega,
      Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (w v) 2]
    unfold x
    rcases show C v % 2 = 0 ∨ C v % 2 = 1 by omega with e | e <;>
      rw [e] <;> simp only [Nat.mul_zero, Nat.mul_one] <;> omega
  have total := good.trans (sum_le_sum (fun v _ => point v))
  rw [sum_add_distrib] at total
  exact (small r).trans (Nat.le_of_add_le_add_right total)

end Pebbling
