module

public import BlochFresh.GreenCoercivity33

@[expose] public section
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace BlochFresh

/-- Sharp two-sided ellipticity of a determinant-one positive tensor under
    the Beltrami trace bound, without a spectral decomposition. -/
theorem green_sharp_energy34 (a b c x y k : ℝ) (ha : 0 < a)
    (hd : a*c-b^2 = 1) (hk : 0 ≤ k) (hk1 : k < 1)
    (ht : a+c ≤ 2*(1+k^2)/(1-k^2)) :
    (1-k)*(x^2+y^2) ≤ (1+k)*tensorEnergy28 a b c x y ∧
    (1-k)*tensorEnergy28 a b c x y ≤ (1+k)*(x^2+y^2) := by
  let N := x^2+y^2
  let E := tensorEnergy28 a b c x y
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hdet : 0 ≤ a*c-b^2 := by rw [hd]; norm_num
  have hE : 0 ≤ E := tensor_quadratic28 a b c x y ha hdet
  have hp : 0 < 1-k^2 := by
    nlinarith [mul_pos (sub_pos.mpr hk1) (show 0 < 1+k by linarith)]
  have htr := (le_div_iff₀ hp).mp ht
  have hid : (a+c)*E*N-E^2-(a*c-b^2)*N^2 =
      (x*(b*x+c*y)-y*(a*x+b*y))^2 := by
    dsimp [E,N,tensorEnergy28]
    ring
  rw [hd,one_mul] at hid
  have hpoly : E^2+N^2 ≤ (a+c)*E*N := by
    linarith only [hid, sq_nonneg (x*(b*x+c*y)-y*(a*x+b*y))]
  have h1 := mul_le_mul_of_nonneg_left hpoly hp.le
  have h2 := mul_le_mul_of_nonneg_right htr (mul_nonneg hE hN)
  have hprod : ((1+k)*E-(1-k)*N)*((1-k)*E-(1+k)*N) ≤ 0 := by
    nlinarith only [h1,h2]
  have hEN : (1-k)*E ≤ (1+k)*E := by nlinarith [mul_nonneg hk hE]
  have hNN : (1-k)*N ≤ (1+k)*N := by nlinarith [mul_nonneg hk hN]
  constructor
  · change (1-k)*N ≤ (1+k)*E
    by_contra! h
    have hleft : (1+k)*E-(1-k)*N < 0 := sub_neg.mpr h
    have hright : (1-k)*E-(1+k)*N < 0 := by linarith
    exact (not_lt_of_ge hprod) (mul_pos_of_neg_of_neg hleft hright)
  · change (1-k)*E ≤ (1+k)*N
    by_contra! h
    have hleft : 0 < (1+k)*E-(1-k)*N := by linarith
    have hright : 0 < (1-k)*E-(1+k)*N := sub_pos.mpr h
    exact (not_lt_of_ge hprod) (mul_pos hleft hright)

/-- Both sharp bounds for the actual Stoilow/raw Green field a.e. -/
theorem factor_green_sharp34 {G H K : ℂ → ℂ} {k : ℝ}
    (h : FactorDerivativeData32 G H K) (hb : BeltramiBound31 G k)
    (hk : 0 ≤ k) (hk1 : k < 1) :
    ∀ᵐ z ∂(volume.restrict unitDisk), ∀ x y : ℝ,
      (1-k)*(x^2+y^2) ≤ (1+k)*tensorEnergy28
        (greenEntries32 (fderiv ℝ G z)).1 (greenEntries32 (fderiv ℝ G z)).2.1
        (greenEntries32 (fderiv ℝ G z)).2.2 x y ∧
      (1-k)*tensorEnergy28
        (greenEntries32 (fderiv ℝ G z)).1 (greenEntries32 (fderiv ℝ G z)).2.1
        (greenEntries32 (fderiv ℝ G z)).2.2 x y ≤ (1+k)*(x^2+y^2) := by
  filter_upwards [factor_green_positive33 h,factor_green_trace33 h hb hk hk1] with z hp ht
  intro x y
  exact green_sharp_energy34 _ _ _ x y k hp.1 hp.2 hk hk1 ht

#print axioms green_sharp_energy34
#print axioms factor_green_sharp34
end BlochFresh
