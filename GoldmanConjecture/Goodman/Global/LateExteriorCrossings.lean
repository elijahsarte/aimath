module

public import Goodman.Global.MixedExteriorCrossings

open Set
@[expose] public section
noncomputable section

namespace Goodman

theorem real_late_samples_not_bivalent (f : ℂ → ℂ) (g : ℝ → ℝ) (hg : Continuous g)
    (hreal : ∀ x : ℝ, f (x : ℂ) = (g x : ℂ)) (w : ℝ)
    (ha : g (-1) < w) (hb : w < g (-1/2)) (hc : g 0 < w) (hd : w < g (5/6)) :
    ¬ AtMostValent 2 f := by
  intro hv
  let a : Fin 3 → ℝ := ![-1,-1/2,0]
  let b : Fin 3 → ℝ := ![-1/2,0,5/6]
  have hφ : Function.Injective (fun x : ℝ => (x : ℂ)) := by
    intro x y h
    change (x : ℂ) = (y : ℂ) at h
    exact congrArg Complex.re h
  have hab : ∀ i, a i < b i := by
    intro i
    fin_cases i <;> norm_num [a,b]
  have hsep : ∀ i j, i < j → b i ≤ a j := by
    intro i j h
    fin_cases i <;> fin_cases j <;> norm_num [a,b] at h <;> norm_num [a,b]
  have hinside : ∀ i x, x ∈ Ioo (a i) (b i) → (x : ℂ) ∈ disk := by
    intro i x hx
    change ‖(x : ℂ)‖ < 1
    rw [Complex.norm_real,Real.norm_eq_abs,abs_lt]
    have hl := hx.1
    have hr := hx.2
    fin_cases i <;> norm_num [a,b] at hl hr <;> constructor <;> linarith only [hl,hr]
  have hcross : ∀ i, (g (a i) < w ∧ w < g (b i)) ∨ (g (b i) < w ∧ w < g (a i)) := by
    intro i
    fin_cases i
    · exact Or.inl ⟨ha,hb⟩
    · exact Or.inr ⟨hc,hb⟩
    · exact Or.inl ⟨hc,hd⟩
  have hh := real_open_crossing_valence_budget f 2 3 hv _ hφ g hg a b w hab hsep hinside
    (fun _ x _ => hreal x) hcross
  omega

theorem real_late_adaptive_samples_not_bivalent (f : ℂ → ℂ) (g : ℝ → ℝ)
    (hg : Continuous g) (hreal : ∀ x : ℝ, f (x : ℂ) = (g x : ℂ))
    (hab : g (-1) < g (-1/2)) (had : g (-1) < g (5/6))
    (hcb : g 0 < g (-1/2)) (hcd : g 0 < g (5/6)) : ¬ AtMostValent 2 f := by
  let l := max (g (-1)) (g 0)
  let h := min (g (-1/2)) (g (5/6))
  have hlb : l < g (-1/2) := max_lt_iff.mpr ⟨hab,hcb⟩
  have hld : l < g (5/6) := max_lt_iff.mpr ⟨had,hcd⟩
  have hlh : l < h := lt_min hlb hld
  let w := (l+h)/2
  have hlw : l < w := by dsimp only [w]; linarith only [hlh]
  have hwh : w < h := by dsimp only [w]; linarith only [hlh]
  exact real_late_samples_not_bivalent f g hg hreal w
    ((le_max_left _ _).trans_lt hlw) (hwh.trans_le (min_le_left _ _))
    ((le_max_right _ _).trans_lt hlw) (hwh.trans_le (min_le_right _ _))

theorem real_late_factor_ratio_samples_not_bivalent (f : ℂ → ℂ) (q : ℝ → ℝ)
    (hq : Continuous q) (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 2/3)
    (hreal : ∀ x : ℝ, f (x : ℂ) = ((x*(x-u)*q x : ℝ) : ℂ))
    (ha : q (-1) ≤ 1/16) (hb : 0 < q (-1/2))
    (hratio : q (-1) ≤ (1/5)*q (-1/2)) (hc : 1 ≤ q (5/6)) : ¬ AtMostValent 2 f := by
  let g : ℝ → ℝ := fun x => x*(x-u)*q x
  have hg : Continuous g := by dsimp only [g]; fun_prop
  have hneg : g (-1) ≤ (1+u)/16 := by
    have hh := mul_le_mul_of_nonneg_left ha (show 0 ≤ 1+u by linarith only [hu0])
    dsimp only [g]
    nlinarith only [hh]
  have hhalf : 0 < g (-1/2) := by
    dsimp only [g]
    exact mul_pos (by nlinarith only [hu0]) hb
  have hpos : (5/36 : ℝ) ≤ g (5/6) := by
    have hh := mul_le_mul (show (5/36 : ℝ) ≤ 5/6*(5/6-u) by linarith only [hu1]) hc
      (show 0 ≤ (1 : ℝ) by norm_num) (show 0 ≤ 5/6*(5/6-u) by linarith only [hu1])
    dsimp only [g]
    nlinarith only [hh]
  have hleft : g (-1) < g (-1/2) := by
    have hh := mul_le_mul_of_nonneg_left hratio (show 0 ≤ 1+u by linarith only [hu0])
    have hd := mul_pos (show 0 < 1/2*(1/2+u)-(1+u)*(1/5) by linarith only [hu0]) hb
    dsimp only [g]
    nlinarith only [hh,hd]
  have hright : g (-1) < g (5/6) := by linarith only [hneg,hpos,hu1]
  have hz : g 0 = 0 := by norm_num [g]
  exact real_late_adaptive_samples_not_bivalent f g hg hreal hleft hright
    (by rw [hz]; exact hhalf) (by rw [hz]; linarith only [hpos])

theorem linear_late_exterior_ratio_samples (c : ℝ) (hc : 3/5 ≤ c) (hc1 : c ≤ 1) :
    (0 ≤ 1-c ∧ 1-c ≤ 2/5) ∧ 1/2 ≤ 1-c/2 ∧ 1 ≤ 1+5*c/6 ∧
      1-c ≤ (4/7)*(1-c/2) := by
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩ <;> linarith only [hc,hc1]

theorem late_separated_exterior_sextic_not_bivalent (u c₁ c₂ c₃ c₄ : ℝ)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 2/3)
    (h₁ : 3/5 ≤ c₁ ∧ c₁ ≤ 1) (h₂ : 3/5 ≤ c₂ ∧ c₂ ≤ 1)
    (h₃ : 3/5 ≤ c₃ ∧ c₃ ≤ 1) (h₄ : 3/5 ≤ c₄ ∧ c₄ ≤ 1) :
    ¬ AtMostValent 2 (fun z : ℂ => z*(z-(u : ℂ))*(1+(c₁ : ℂ)*z)*(1+(c₂ : ℂ)*z)*
      (1+(c₃ : ℂ)*z)*(1+(c₄ : ℂ)*z)) := by
  let q : ℝ → ℝ := fun x => (1+c₁*x)*(1+c₂*x)*(1+c₃*x)*(1+c₄*x)
  have hq : Continuous q := by dsimp only [q]; fun_prop
  have hreal : ∀ x : ℝ, (x : ℂ)*((x : ℂ)-(u : ℂ))*(1+(c₁ : ℂ)*(x : ℂ))*(1+(c₂ : ℂ)*(x : ℂ))*
      (1+(c₃ : ℂ)*(x : ℂ))*(1+(c₄ : ℂ)*(x : ℂ)) = ((x*(x-u)*q x : ℝ) : ℂ) := by
    intro x
    dsimp only [q]
    push_cast; ring
  obtain ⟨ha,hb,hc,hd⟩ := linear_late_exterior_ratio_samples c₁ h₁.1 h₁.2
  obtain ⟨Ha,Hb,Hc,Hd⟩ := linear_late_exterior_ratio_samples c₂ h₂.1 h₂.2
  obtain ⟨ia,ib,ic,id'⟩ := linear_late_exterior_ratio_samples c₃ h₃.1 h₃.2
  obtain ⟨Ia,Ib,Ic,Id⟩ := linear_late_exterior_ratio_samples c₄ h₄.1 h₄.2
  have hneg : q (-1) ≤ 1/16 := by
    calc
      q (-1) = (1-c₁)*(1-c₂)*(1-c₃)*(1-c₄) := by dsimp only [q]; ring
      _ ≤ (2/5 : ℝ)*(2/5)*(2/5)*(2/5) := real_four_product_mono _ _ _ _ _ _ _ _ ha.1 Ha.1 ia.1 Ia.1 ha.2 Ha.2 ia.2 Ia.2
      _ ≤ 1/16 := by norm_num
  have hh : (1/16 : ℝ) ≤ q (-1/2) := by
    calc
      (1/16 : ℝ) = (1/2)*(1/2)*(1/2)*(1/2) := by norm_num
      _ ≤ (1-c₁/2)*(1-c₂/2)*(1-c₃/2)*(1-c₄/2) := real_four_product_mono _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb Hb ib Ib
      _ = q (-1/2) := by dsimp only [q]; ring
  have hhalf : 0 < q (-1/2) := by linarith only [hh]
  have hratio : q (-1) ≤ (1/5)*q (-1/2) := by
    have hr : q (-1) ≤ (256/2401)*q (-1/2) := by
      have he := real_four_product_mono _ _ _ _ _ _ _ _ ha.1 Ha.1 ia.1 Ia.1 hd Hd id' Id
      dsimp only [q]
      nlinarith only [he]
    have he := mul_le_mul_of_nonneg_right (show (256/2401 : ℝ) ≤ 1/5 by norm_num) hhalf.le
    exact hr.trans he
  have hpos : 1 ≤ q (5/6) := by
    calc
      (1 : ℝ) = 1*1*1*1 := by norm_num
      _ ≤ (1+5*c₁/6)*(1+5*c₂/6)*(1+5*c₃/6)*(1+5*c₄/6) := real_four_product_mono _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc Hc ic Ic
      _ = q (5/6) := by dsimp only [q]; ring
  exact real_late_factor_ratio_samples_not_bivalent _ q hq u hu0 hu1 hreal hneg hhalf hratio hpos

theorem late_mixed_exterior_sextic_not_bivalent (u c d a b : ℝ)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 2/3)
    (hc : 3/5 ≤ c) (hc1 : c ≤ 1) (hd : 3/5 ≤ d) (hd1 : d ≤ 1)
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
  obtain ⟨C1,C2,C3,C4⟩ := linear_late_exterior_ratio_samples c hc hc1
  obtain ⟨D1,D2,D3,D4⟩ := linear_late_exterior_ratio_samples d hd hd1
  obtain ⟨A1,A2,A3,A4⟩ := conjugate_quadratic_ratio_samples a b ha ha1 hab hb1
  have hneg : q (-1) ≤ 1/16 := by
    calc
      q (-1) = (1-c)*(1-d)*(1-2*a+b)*1 := by dsimp only [q]; ring
      _ ≤ (2/5 : ℝ)*(2/5)*(1/8)*1 := real_four_product_mono _ _ _ _ _ _ _ _ C1.1 D1.1 A1.1 (by norm_num) C1.2 D1.2 A1.2 le_rfl
      _ ≤ 1/16 := by norm_num
  have hh : (1/16 : ℝ) ≤ q (-1/2) := by
    calc
      (1/16 : ℝ) = (1/2)*(1/2)*(1/4)*1 := by norm_num
      _ ≤ (1-c/2)*(1-d/2)*(1-a+b/4)*1 := real_four_product_mono _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) C2 D2 A2 le_rfl
      _ = q (-1/2) := by dsimp only [q]; ring
  have hhalf : 0 < q (-1/2) := by linarith only [hh]
  have hratio : q (-1) ≤ (1/5)*q (-1/2) := by
    have hr : q (-1) ≤ (32/245)*q (-1/2) := by
      have he := real_four_product_mono _ _ _ _ _ _ _ _ C1.1 D1.1 A1.1 (show (0 : ℝ) ≤ 1 by norm_num) C4 D4 A4 (show (1 : ℝ) ≤ 1 by norm_num)
      dsimp only [q]
      nlinarith only [he]
    have he := mul_le_mul_of_nonneg_right (show (32/245 : ℝ) ≤ 1/5 by norm_num) hhalf.le
    exact hr.trans he
  have Apos : (1 : ℝ) ≤ 1+5*a/3+25*b/36 := by
    have hb : 0 ≤ b := (sq_nonneg a).trans hab
    linarith only [ha,hb,A3]
  have hpos : 1 ≤ q (5/6) := by
    calc
      (1 : ℝ) = 1*1*1*1 := by norm_num
      _ ≤ (1+5*c/6)*(1+5*d/6)*(1+5*a/3+25*b/36)*1 := real_four_product_mono _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) C3 D3 Apos le_rfl
      _ = q (5/6) := by dsimp only [q]; ring
  exact real_late_factor_ratio_samples_not_bivalent _ q hq u hu0 hu1 hreal hneg hhalf hratio hpos

end Goodman
end
end
