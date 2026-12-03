module

public import Goodman.Composition.Koebe

open scoped BigOperators
@[expose] public section
noncomputable section

namespace Goodman

theorem koebe_analyticOnNhd : AnalyticOnNhd ℂ koebe disk := by
  intro z hz
  exact analyticAt_id.div ((analyticAt_const.sub analyticAt_id).pow 2)
    (pow_ne_zero _ (koebe_denominator_ne hz))

theorem koebe_represents : Represents koebe (fun n => (n : ℂ)) :=
  ⟨Nat.cast_zero, fun _ hz => hasSum_coe_mul_geometric_of_norm_lt_one hz⟩

/-- A polynomial of positive degree composed with an injection on the disk
    takes each value at most its degree many times. -/
theorem polynomial_comp_atMostValent {g : ℂ → ℂ} (hg : Set.InjOn g disk)
    (P : Polynomial ℂ) {p : ℕ} (hpos : 0 < P.natDegree) (hp : P.natDegree ≤ p) :
    AtMostValent p (fun z => P.eval (g z)) := by
  classical
  intro w z hz hw hi
  have hne : P - Polynomial.C w ≠ 0 := by
    intro he
    rw [sub_eq_zero.mp he, Polynomial.natDegree_C] at hpos
    omega
  let Q := P - Polynomial.C w
  let root (i : Fin (p+1)) : Q.roots.toFinset :=
    ⟨g (z i), Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).2
      (by simpa only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero]
          using hw i))⟩
  have hr : Function.Injective root := fun i j he =>
    hi (hg (hz i) (hz j) (congrArg Subtype.val he))
  have hcard := Fintype.card_le_of_injective root hr
  have hle : Q.roots.toFinset.card ≤ Q.natDegree :=
    Q.roots.toFinset_card_le.trans (Polynomial.card_roots' Q)
  change (P - Polynomial.C w).roots.toFinset.card ≤ (P - Polynomial.C w).natDegree at hle
  rw [Polynomial.natDegree_sub_C] at hle
  simp only [Fintype.card_fin, Fintype.card_coe] at hcard
  exact (Nat.not_succ_le_self p) (hcard.trans (hle.trans hp))

/-- The coefficient of degree n in the m-th power of the Koebe map. -/
def koebePowerCoeff (m n : ℕ) : ℂ :=
  ((n + m - 1).choose (2*m - 1) : ℕ)

theorem koebePower_represents {m : ℕ} (hm : 0 < m) :
    Represents (fun z => koebe z ^ m) (koebePowerCoeff m) := by
  have below {i : ℕ} (hi : i < m) : koebePowerCoeff m i = 0 := by
    simp only [koebePowerCoeff, Nat.choose_eq_zero_of_lt (by omega : i + m - 1 < 2*m - 1),
      Nat.cast_zero]
  refine ⟨below hm, fun z hz => ?_⟩
  rw [← hasSum_nat_add_iff' m]
  have hsum : (∑ i ∈ Finset.range m, koebePowerCoeff m i * z ^ i) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [below (Finset.mem_range.mp hi), zero_mul]
  rw [hsum, sub_zero]
  convert (hasSum_choose_mul_geometric_of_norm_lt_one (2*m - 1) (show ‖z‖ < 1 from hz)).mul_left
    (z ^ m) using 1
  · funext n
    rw [koebePowerCoeff, show n + m + m - 1 = n + (2*m - 1) by omega, pow_add]
    ring
  · change (z / (1-z)^2)^m = z^m * (1 / (1-z)^(2*m - 1 + 1))
    rw [div_pow, ← pow_mul, show 2*m - 1 + 1 = 2*m by omega]
    ring

theorem koebePower_atMostValent {m : ℕ} (hm : 0 < m) :
    AtMostValent m (fun z => koebe z ^ m) := by
  simpa using polynomial_comp_atMostValent koebe_injOn (Polynomial.X ^ m)
    (by simpa using hm) (by simp : (Polynomial.X ^ m : Polynomial ℂ).natDegree ≤ m)

/-- The last Goodman weight is exactly the nth Koebe-power coefficient. -/
theorem d_diagonal_eq_choose {p n : ℕ} (hp : 0 < p) (hn : p < n) :
    D p p n = ((n + p - 1).choose (2*p - 1) : ℝ) := by
  have hf := Nat.choose_mul_factorial_mul_factorial (by omega : 2*p - 1 ≤ n+p-1)
  rw [show n+p-1-(2*p-1) = n-p by omega] at hf
  have hc : (((n+p-1).choose (2*p-1) : ℕ) : ℝ) *
      ((2*p-1).factorial : ℝ) * ((n-p).factorial : ℝ) = ((n+p-1).factorial : ℝ) :=
    by exact_mod_cast hf
  have step (a : ℕ) (ha : 0 < a) :
      (a.factorial : ℝ) = (a : ℝ) * ((a-1).factorial : ℝ) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    simp [Nat.factorial_succ]
  have hnp : (p : ℝ) < n := by exact_mod_cast hn
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hpos : 0 < (n : ℝ)^2 - (p : ℝ)^2 := by nlinarith [sq_nonneg ((n : ℝ)-p)]
  unfold D
  rw [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one,
    show p+p = 2*p by omega, step (n+p) (by omega), step (2*p) (by omega)]
  rw [step (n-p) (by omega), Nat.cast_sub hn.le] at hc
  push_cast
  apply (div_eq_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero (by positivity) (by positivity))
    (by positivity)) hpos.ne')).2
  linear_combination 2 * (p : ℝ) * ((n : ℝ) + p) * (-hc)

/-- Equality in Goodman's bound for the admissible function K^p at every
    index above p. This certifies optimality of the coefficient of |b_p|. -/
theorem koebePower_goodman_equality {p n : ℕ} (hp : 0 < p) (hn : p < n) :
    ‖koebePowerCoeff p n‖ = bound p n (koebePowerCoeff p) := by
  have hnorm (j : ℕ) : ‖koebePowerCoeff p j‖ = ((j+p-1).choose (2*p-1) : ℝ) := by
    simp [koebePowerCoeff]
  unfold bound
  rw [Finset.sum_eq_single_of_mem (p-1) (Finset.mem_range.mpr (by omega))]
  · rw [show p-1+1 = p by omega, hnorm p, show p+p-1 = 2*p-1 by omega, Nat.choose_self,
      Nat.cast_one, mul_one, hnorm n, d_diagonal_eq_choose hp hn]
  · intro j hj hne
    have hjp := Finset.mem_range.mp hj
    rw [hnorm, Nat.choose_eq_zero_of_lt (by omega : j+1+p-1 < 2*p-1), Nat.cast_zero, mul_zero]

/-- The equality examples meet all hypotheses imposed on functions in the conjecture. -/
theorem koebePower_extremal {p n : ℕ} (hp : 0 < p) (hn : p < n) :
    AnalyticOnNhd ℂ (fun z => koebe z ^ p) disk ∧
    AtMostValent p (fun z => koebe z ^ p) ∧
    Represents (fun z => koebe z ^ p) (koebePowerCoeff p) ∧
    ‖koebePowerCoeff p n‖ = bound p n (koebePowerCoeff p) :=
  ⟨fun z hz => (koebe_analyticOnNhd z hz).pow p, koebePower_atMostValent hp,
    koebePower_represents hp, koebePower_goodman_equality hp hn⟩

end Goodman
end
end
