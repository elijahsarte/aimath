module

public import Goodman.Global.RealCrossings

@[expose] public section
noncomputable section

namespace Goodman

/-- An asymmetric pair of quadratic factor budgets: a weaker and a stronger sector. -/
theorem asymmetric_quadratic_ratio_samples (a b : ℝ) (ha : 7/8 ≤ a) (ha1 : a ≤ 1)
    (hab : a^2 ≤ b) (hb1 : b ≤ 1) :
    (0 ≤ 1-2*a+b ∧ 1-2*a+b ≤ 1/4) ∧ 1/4 ≤ 1-a+b/4 ∧ 1 ≤ 1+a+b/4 ∧
      1-2*a+b ≤ (2/3)*(1-a+b/4) := by
  have hsq : 0 ≤ (a-1)^2 := sq_nonneg _
  have hb : 0 ≤ b := (sq_nonneg a).trans hab
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · nlinarith only [hab,hsq]
  · linarith only [ha,hb1]
  · nlinarith only [hab,hsq,ha1]
  · linarith only [ha,hb]
  · linarith only [ha,hb1]

theorem strong_quadratic_ratio_samples (a b : ℝ) (ha : 31/32 ≤ a) (ha1 : a ≤ 1)
    (hab : a^2 ≤ b) (hb1 : b ≤ 1) :
    (0 ≤ 1-2*a+b ∧ 1-2*a+b ≤ 1/16) ∧ 1/4 ≤ 1-a+b/4 ∧ 1 ≤ 1+a+b/4 ∧
      1-2*a+b ≤ (2/9)*(1-a+b/4) := by
  obtain ⟨h1,h2,h3⟩ := conjugate_quadratic_samples a b ha ha1 hab hb1
  exact ⟨h1,h2,h3,by linarith only [ha,hb1]⟩

theorem asymmetric_conjugate_pair_exterior_sextic_not_bivalent (u a b A B : ℝ)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 4/11)
    (ha : 7/8 ≤ a) (ha1 : a ≤ 1) (hab : a^2 ≤ b) (hb1 : b ≤ 1)
    (hA : 31/32 ≤ A) (hA1 : A ≤ 1) (hAB : A^2 ≤ B) (hB1 : B ≤ 1) :
    ¬ AtMostValent 2 (fun z : ℂ => z*(z-(u : ℂ))*(1+2*(a : ℂ)*z+(b : ℂ)*z^2)*
      (1+2*(A : ℂ)*z+(B : ℂ)*z^2)) := by
  let q : ℝ → ℝ := fun x => (1+2*a*x+b*x^2)*(1+2*A*x+B*x^2)
  have hq : Continuous q := by dsimp only [q]; fun_prop
  have hreal : ∀ x : ℝ, (x : ℂ)*((x : ℂ)-(u : ℂ))*(1+2*(a : ℂ)*(x : ℂ)+(b : ℂ)*(x : ℂ)^2)*
      (1+2*(A : ℂ)*(x : ℂ)+(B : ℂ)*(x : ℂ)^2) = ((x*(x-u)*q x : ℝ) : ℂ) := by
    intro x
    dsimp only [q]
    push_cast; ring
  obtain ⟨h1,h2,h3,h4⟩ := asymmetric_quadratic_ratio_samples a b ha ha1 hab hb1
  obtain ⟨H1,H2,H3,H4⟩ := strong_quadratic_ratio_samples A B hA hA1 hAB hB1
  have hneg : q (-1) ≤ 1/64 := by
    calc
      q (-1) = (1-2*a+b)*(1-2*A+B) := by dsimp only [q]; ring
      _ ≤ (1/4 : ℝ)*(1/16) := mul_le_mul h1.2 H1.2 H1.1 (by norm_num)
      _ = 1/64 := by norm_num
  have hhalf : 0 < q (-1/2) := by
    have hh := mul_pos (show 0 < 1-a+b/4 by linarith only [h2]) (show 0 < 1-A+B/4 by linarith only [H2])
    dsimp only [q]
    nlinarith only [hh]
  have hratio : q (-1) ≤ (4/25)*q (-1/2) := by
    have hr : q (-1) ≤ (4/27)*q (-1/2) := by
      have hh := mul_le_mul h4 H4 H1.1 (show 0 ≤ (2/3)*(1-a+b/4) by linarith only [h2])
      dsimp only [q]
      nlinarith only [hh]
    exact hr.trans (mul_le_mul_of_nonneg_right (by norm_num : (4/27 : ℝ) ≤ 4/25) hhalf.le)
  have hpos : 1 ≤ q (1/2) := by
    calc
      (1 : ℝ) = 1*1 := by norm_num
      _ ≤ (1+a+b/4)*(1+A+B/4) := mul_le_mul h3 H3 (by norm_num) ((by norm_num : (0 : ℝ) ≤ 1).trans h3)
      _ = q (1/2) := by dsimp only [q]; ring
  exact real_factor_ratio_samples_not_bivalent _ q hq u hu0 hu1 hreal hneg hhalf hratio hpos

end Goodman
end
end
