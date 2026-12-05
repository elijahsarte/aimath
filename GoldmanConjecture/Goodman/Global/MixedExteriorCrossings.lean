module

public import Goodman.Global.RealCrossings

@[expose] public section
noncomputable section

namespace Goodman

/-- A real reciprocal factor in [2/3,1] satisfies a relative boundary bound. -/
theorem linear_exterior_ratio_samples (c : ℝ) (hc : 2/3 ≤ c) (hc1 : c ≤ 1) :
    (0 ≤ 1-c ∧ 1-c ≤ 1/3) ∧ 1/2 ≤ 1-c/2 ∧ 1 ≤ 1+c/2 ∧
      1-c ≤ (1/2)*(1-c/2) := by
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩ <;> linarith only [hc,hc1]

/-- Four independently placed real exterior roots, with an expanded reciprocal interval. -/
theorem wider_separated_exterior_sextic_not_bivalent (u c₁ c₂ c₃ c₄ : ℝ)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 4/11)
    (h₁ : 2/3 ≤ c₁ ∧ c₁ ≤ 1) (h₂ : 2/3 ≤ c₂ ∧ c₂ ≤ 1)
    (h₃ : 2/3 ≤ c₃ ∧ c₃ ≤ 1) (h₄ : 2/3 ≤ c₄ ∧ c₄ ≤ 1) :
    ¬ AtMostValent 2 (fun z : ℂ => z*(z-(u : ℂ))*(1+(c₁ : ℂ)*z)*(1+(c₂ : ℂ)*z)*
      (1+(c₃ : ℂ)*z)*(1+(c₄ : ℂ)*z)) := by
  let q : ℝ → ℝ := fun x => (1+c₁*x)*(1+c₂*x)*(1+c₃*x)*(1+c₄*x)
  have hq : Continuous q := by dsimp only [q]; fun_prop
  have hreal : ∀ x : ℝ, (x : ℂ)*((x : ℂ)-(u : ℂ))*(1+(c₁ : ℂ)*(x : ℂ))*(1+(c₂ : ℂ)*(x : ℂ))*
      (1+(c₃ : ℂ)*(x : ℂ))*(1+(c₄ : ℂ)*(x : ℂ)) = ((x*(x-u)*q x : ℝ) : ℂ) := by
    intro x
    dsimp only [q]
    push_cast; ring
  obtain ⟨ha,hb,hc,hd⟩ := linear_exterior_ratio_samples c₁ h₁.1 h₁.2
  obtain ⟨Ha,Hb,Hc,Hd⟩ := linear_exterior_ratio_samples c₂ h₂.1 h₂.2
  obtain ⟨ia,ib,ic,id'⟩ := linear_exterior_ratio_samples c₃ h₃.1 h₃.2
  obtain ⟨Ia,Ib,Ic,Id⟩ := linear_exterior_ratio_samples c₄ h₄.1 h₄.2
  have hneg : q (-1) ≤ 1/64 := by
    calc
      q (-1) = (1-c₁)*(1-c₂)*(1-c₃)*(1-c₄) := by dsimp only [q]; ring
      _ ≤ (1/3 : ℝ)*(1/3)*(1/3)*(1/3) := real_four_product_mono _ _ _ _ _ _ _ _ ha.1 Ha.1 ia.1 Ia.1 ha.2 Ha.2 ia.2 Ia.2
      _ ≤ 1/64 := by norm_num
  have hh : (1/16 : ℝ) ≤ q (-1/2) := by
    calc
      (1/16 : ℝ) = (1/2)*(1/2)*(1/2)*(1/2) := by norm_num
      _ ≤ (1-c₁/2)*(1-c₂/2)*(1-c₃/2)*(1-c₄/2) := real_four_product_mono _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb Hb ib Ib
      _ = q (-1/2) := by dsimp only [q]; ring
  have hhalf : 0 < q (-1/2) := by linarith only [hh]
  have hratio : q (-1) ≤ (4/25)*q (-1/2) := by
    have hr : q (-1) ≤ (1/16)*q (-1/2) := by
      have he := real_four_product_mono _ _ _ _ _ _ _ _ ha.1 Ha.1 ia.1 Ia.1 hd Hd id' Id
      dsimp only [q]
      nlinarith only [he]
    have he := mul_le_mul_of_nonneg_right (show (1/16 : ℝ) ≤ 4/25 by norm_num) hhalf.le
    exact hr.trans he
  have hpos : 1 ≤ q (1/2) := by
    calc
      (1 : ℝ) = 1*1*1*1 := by norm_num
      _ ≤ (1+c₁/2)*(1+c₂/2)*(1+c₃/2)*(1+c₄/2) := real_four_product_mono _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc Hc ic Ic
      _ = q (1/2) := by dsimp only [q]; ring
  exact real_factor_ratio_samples_not_bivalent _ q hq u hu0 hu1 hreal hneg hhalf hratio hpos

/-- Two real exterior roots and one independent conjugate exterior pair. -/
theorem mixed_exterior_sextic_not_bivalent (u c d a b : ℝ)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 4/11)
    (hc : 2/3 ≤ c) (hc1 : c ≤ 1) (hd : 2/3 ≤ d) (hd1 : d ≤ 1)
    (ha : 15/16 ≤ a) (ha1 : a ≤ 1) (hab : a^2 ≤ b) (hb1 : b ≤ 1) :
    ¬ AtMostValent 2 (fun z : ℂ => z*(z-(u : ℂ))*(1+(c : ℂ)*z)*(1+(d : ℂ)*z)*
      (1+2*(a : ℂ)*z+(b : ℂ)*z^2)) := by
  let q : ℝ → ℝ := fun x => (1+c*x)*(1+d*x)*(1+2*a*x+b*x^2)
  have hq : Continuous q := by dsimp only [q]; fun_prop
  have hreal : ∀ x : ℝ, (x : ℂ)*((x : ℂ)-(u : ℂ))*(1+(c : ℂ)*(x : ℂ))*(1+(d : ℂ)*(x : ℂ))*
      (1+2*(a : ℂ)*(x : ℂ)+(b : ℂ)*(x : ℂ)^2) = ((x*(x-u)*q x : ℝ) : ℂ) := by
    intro x
    dsimp only [q]
    push_cast; ring
  obtain ⟨C1,C2,C3,C4⟩ := linear_exterior_ratio_samples c hc hc1
  obtain ⟨D1,D2,D3,D4⟩ := linear_exterior_ratio_samples d hd hd1
  obtain ⟨A1,A2,A3,A4⟩ := conjugate_quadratic_ratio_samples a b ha ha1 hab hb1
  have hneg : q (-1) ≤ 1/64 := by
    calc
      q (-1) = (1-c)*(1-d)*(1-2*a+b)*1 := by dsimp only [q]; ring
      _ ≤ (1/3 : ℝ)*(1/3)*(1/8)*1 := real_four_product_mono _ _ _ _ _ _ _ _ C1.1 D1.1 A1.1 (by norm_num) C1.2 D1.2 A1.2 le_rfl
      _ ≤ 1/64 := by norm_num
  have hh : (1/16 : ℝ) ≤ q (-1/2) := by
    calc
      (1/16 : ℝ) = (1/2)*(1/2)*(1/4)*1 := by norm_num
      _ ≤ (1-c/2)*(1-d/2)*(1-a+b/4)*1 := real_four_product_mono _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) C2 D2 A2 le_rfl
      _ = q (-1/2) := by dsimp only [q]; ring
  have hhalf : 0 < q (-1/2) := by linarith only [hh]
  have hratio : q (-1) ≤ (4/25)*q (-1/2) := by
    have hr : q (-1) ≤ (1/10)*q (-1/2) := by
      have he := real_four_product_mono _ _ _ _ _ _ _ _ C1.1 D1.1 A1.1 (show (0 : ℝ) ≤ 1 by norm_num) C4 D4 A4 (show (1 : ℝ) ≤ 1 by norm_num)
      dsimp only [q]
      nlinarith only [he]
    have he := mul_le_mul_of_nonneg_right (show (1/10 : ℝ) ≤ 4/25 by norm_num) hhalf.le
    exact hr.trans he
  have hpos : 1 ≤ q (1/2) := by
    calc
      (1 : ℝ) = 1*1*1*1 := by norm_num
      _ ≤ (1+c/2)*(1+d/2)*(1+a+b/4)*1 := real_four_product_mono _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) C3 D3 A3 le_rfl
      _ = q (1/2) := by dsimp only [q]; ring
  exact real_factor_ratio_samples_not_bivalent _ q hq u hu0 hu1 hreal hneg hhalf hratio hpos

end Goodman
end
end
