module

public import BlochFresh.PunctureFrontier25
public import BlochFresh.CriticalCoefficient15

@[expose] public section
noncomputable section
namespace BlochFresh

/-- The disk radius is part of the data: zeros outside it do not count. -/
def punctureSplit26 (f : ℂ → ℂ) (R e : ℝ) (m n : ℕ) : Prop :=
  ∃ s t : Finset ℂ, s.card ≤ m ∧ t.card ≤ n ∧ Disjoint s t ∧
    (∀ z ∈ s, (577/1000 : ℝ) ≤ ‖z‖ ∧ ‖z‖ < R) ∧
    (∀ z ∈ t, e ≤ ‖z‖ ∧ ‖z‖ < R) ∧
    (∀ z : ℂ, ‖z‖ < R → deriv f z = 0 → z ∈ s ∨ z ∈ t)

theorem puncture_scale026 {f : ℂ → ℂ} (hf : Normalized f)
    (hp : punctureSplit26 f (960/1000) (577/1000) 2 0) :
    Schlicht f (448503/1000000) := by
  obtain ⟨s,t,hsn,htn,hst,hs,ht,hcrit⟩ := hp
  have hns : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
  have hnt : t.card = 0 := by omega
  have hb : (448503/1000000 : ℝ) < (51/100 : ℝ)*((960/1000 : ℝ)*
      (punctureFactor13 ((577/1000 : ℝ)/(960/1000)))^s.card*
      (punctureFactor13 ((577/1000 : ℝ)/(960/1000)))^t.card) := by
    rcases hns with hsa | hsa | hsa <;> norm_num [hsa, hnt, punctureFactor13]
  exact weighted_puncture_lower14 s t hf (d := 577/1000) (e := 577/1000) (R := 960/1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hst hs ht hcrit (by norm_num) hb

theorem puncture_scale126 {f : ℂ → ℂ} (hf : Normalized f)
    (hp : punctureSplit26 f (970/1000) (651/1000) 1 2) :
    Schlicht f (448503/1000000) := by
  obtain ⟨s,t,hsn,htn,hst,hs,ht,hcrit⟩ := hp
  have hns : s.card = 0 ∨ s.card = 1 := by omega
  have hnt : t.card = 0 ∨ t.card = 1 ∨ t.card = 2 := by omega
  have hb : (448503/1000000 : ℝ) < (51/100 : ℝ)*((970/1000 : ℝ)*
      (punctureFactor13 ((577/1000 : ℝ)/(970/1000)))^s.card*
      (punctureFactor13 ((651/1000 : ℝ)/(970/1000)))^t.card) := by
    rcases hns with hsa | hsa <;> rcases hnt with hta | hta | hta <;>
      norm_num [hsa, hta, punctureFactor13]
  exact weighted_puncture_lower14 s t hf (d := 577/1000) (e := 651/1000) (R := 970/1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hst hs ht hcrit (by norm_num) hb

theorem puncture_scale226 {f : ℂ → ℂ} (hf : Normalized f)
    (hp : punctureSplit26 f (980/1000) (690/1000) 1 3) :
    Schlicht f (448503/1000000) := by
  obtain ⟨s,t,hsn,htn,hst,hs,ht,hcrit⟩ := hp
  have hns : s.card = 0 ∨ s.card = 1 := by omega
  have hnt : t.card = 0 ∨ t.card = 1 ∨ t.card = 2 ∨ t.card = 3 := by omega
  have hb : (448503/1000000 : ℝ) < (51/100 : ℝ)*((980/1000 : ℝ)*
      (punctureFactor13 ((577/1000 : ℝ)/(980/1000)))^s.card*
      (punctureFactor13 ((690/1000 : ℝ)/(980/1000)))^t.card) := by
    rcases hns with hsa | hsa <;> rcases hnt with hta | hta | hta | hta <;>
      norm_num [hsa, hta, punctureFactor13]
  exact weighted_puncture_lower14 s t hf (d := 577/1000) (e := 690/1000) (R := 980/1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hst hs ht hcrit (by norm_num) hb

theorem puncture_scale326 {f : ℂ → ℂ} (hf : Normalized f)
    (hp : punctureSplit26 f (990/1000) (650/1000) 0 4) :
    Schlicht f (448503/1000000) := by
  obtain ⟨s,t,hsn,htn,hst,hs,ht,hcrit⟩ := hp
  have hns : s.card = 0 := by omega
  have hnt : t.card = 0 ∨ t.card = 1 ∨ t.card = 2 ∨ t.card = 3 ∨ t.card = 4 := by omega
  have hb : (448503/1000000 : ℝ) < (51/100 : ℝ)*((990/1000 : ℝ)*
      (punctureFactor13 ((577/1000 : ℝ)/(990/1000)))^s.card*
      (punctureFactor13 ((650/1000 : ℝ)/(990/1000)))^t.card) := by
    rcases hnt with hta | hta | hta | hta | hta <;> norm_num [hns, hta, punctureFactor13]
  exact weighted_puncture_lower14 s t hf (d := 577/1000) (e := 650/1000) (R := 990/1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hst hs ht hcrit (by norm_num) hb

theorem puncture_scale426 {f : ℂ → ℂ} (hf : Normalized f)
    (hp : punctureSplit26 f (990/1000) (805/1000) 2 3) :
    Schlicht f (448503/1000000) := by
  obtain ⟨s,t,hsn,htn,hst,hs,ht,hcrit⟩ := hp
  have hns : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
  have hnt : t.card = 0 ∨ t.card = 1 ∨ t.card = 2 ∨ t.card = 3 := by omega
  have hb : (448503/1000000 : ℝ) < (51/100 : ℝ)*((990/1000 : ℝ)*
      (punctureFactor13 ((577/1000 : ℝ)/(990/1000)))^s.card*
      (punctureFactor13 ((805/1000 : ℝ)/(990/1000)))^t.card) := by
    rcases hns with hsa | hsa | hsa <;> rcases hnt with hta | hta | hta | hta <;>
      norm_num [hsa, hta, punctureFactor13]
  exact weighted_puncture_lower14 s t hf (d := 577/1000) (e := 805/1000) (R := 990/1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hst hs ht hcrit (by norm_num) hb

/-- Three sufficiently close critical points force a small second
    Taylor coefficient, without a bound on the total critical count. -/
def closeTriple26 (f : ℂ → ℂ) : Prop :=
  ∃ a b c : ℂ, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    ((577/1000 : ℝ) ≤ ‖a‖ ∧ ‖a‖ ≤ 5797/10000 ∧ deriv f a = 0) ∧
    ((577/1000 : ℝ) ≤ ‖b‖ ∧ ‖b‖ ≤ 5797/10000 ∧ deriv f b = 0) ∧
    ((577/1000 : ℝ) ≤ ‖c‖ ∧ ‖c‖ ≤ 5797/10000 ∧ deriv f c = 0)

theorem close_triple_disk26 {f : ℂ → ℂ} (hf : BlochNormalized f)
    (hp : closeTriple26 f) : Schlicht f (448503/1000000) := by
  obtain ⟨a,b,c,hab,hac,hbc,ha,hb,hc⟩ := hp
  have hsmall := le_trans (three_zero_coeff15 f hf a b c hab hac hbc ha hb hc) triple_bound_small15.le
  exact schlicht_shrink (coefficient_region70_15 f hf hsmall) (by norm_num) (by norm_num)

def criticalRegion26 (f : ℂ → ℂ) : Prop :=
  punctureSplit26 f (960/1000) (577/1000) 2 0 ∨
  punctureSplit26 f (970/1000) (651/1000) 1 2 ∨
  punctureSplit26 f (980/1000) (690/1000) 1 3 ∨
  punctureSplit26 f (990/1000) (650/1000) 0 4 ∨
  punctureSplit26 f (990/1000) (805/1000) 2 3 ∨
  closeTriple26 f

theorem critical_region_disk26 {f : ℂ → ℂ} (hf : BlochNormalized f)
    (hp : criticalRegion26 f) : Schlicht f (448503/1000000) := by
  rcases hp with hp | hp | hp | hp | hp | hp
  · exact puncture_scale026 hf.1 hp
  · exact puncture_scale126 hf.1 hp
  · exact puncture_scale226 hf.1 hp
  · exact puncture_scale326 hf.1 hp
  · exact puncture_scale426 hf.1 hp
  · exact close_triple_disk26 hf hp

#print axioms critical_region_disk26
#print axioms close_triple_disk26
end BlochFresh
