module

public import BlochFresh.WeightedPunctures14

@[expose] public section
open Set
noncomputable section
namespace BlochFresh

/-- A second, independent lower route: two inner critical points and
    one outer point cannot obstruct a radius 0.448503 if this covers all
    critical points in the disk of radius .999. -/
theorem puncture_two_one25 {f : ℂ → ℂ} (s t : Finset ℂ)
    (hf : Normalized f) (hsn : s.card ≤ 2) (htn : t.card ≤ 1)
    (hst : Disjoint s t)
    (hs : ∀ z ∈ s, (577/1000 : ℝ) ≤ ‖z‖ ∧ ‖z‖ < 999/1000)
    (ht : ∀ z ∈ t, (663/1000 : ℝ) ≤ ‖z‖ ∧ ‖z‖ < 999/1000)
    (hcrit : ∀ z : ℂ, ‖z‖ < 999/1000 → deriv f z = 0 → z ∈ s ∨ z ∈ t) :
    Schlicht f (448503/1000000) := by
  have hns : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
  have hnt : t.card = 0 ∨ t.card = 1 := by omega
  have hb : (448503/1000000 : ℝ) < (51/100 : ℝ)*((999/1000 : ℝ)*
      (punctureFactor13 ((577/1000 : ℝ)/(999/1000)))^s.card*
      (punctureFactor13 ((663/1000 : ℝ)/(999/1000)))^t.card) := by
    rcases hns with hsa | hsa | hsa <;> rcases hnt with hta | hta <;>
      norm_num [hsa, hta, punctureFactor13]
  exact weighted_puncture_lower14 s t hf (d := 577/1000) (e := 663/1000) (R := 999/1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hst hs ht hcrit (by norm_num) hb

/-- If there are at most four critical points, two of them beyond .748,
    the same target follows independently of their angular positions. -/
theorem puncture_two_two25 {f : ℂ → ℂ} (s t : Finset ℂ)
    (hf : Normalized f) (hsn : s.card ≤ 2) (htn : t.card ≤ 2)
    (hst : Disjoint s t)
    (hs : ∀ z ∈ s, (577/1000 : ℝ) ≤ ‖z‖ ∧ ‖z‖ < 999/1000)
    (ht : ∀ z ∈ t, (748/1000 : ℝ) ≤ ‖z‖ ∧ ‖z‖ < 999/1000)
    (hcrit : ∀ z : ℂ, ‖z‖ < 999/1000 → deriv f z = 0 → z ∈ s ∨ z ∈ t) :
    Schlicht f (448503/1000000) := by
  have hns : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
  have hnt : t.card = 0 ∨ t.card = 1 ∨ t.card = 2 := by omega
  have hb : (448503/1000000 : ℝ) < (51/100 : ℝ)*((999/1000 : ℝ)*
      (punctureFactor13 ((577/1000 : ℝ)/(999/1000)))^s.card*
      (punctureFactor13 ((748/1000 : ℝ)/(999/1000)))^t.card) := by
    rcases hns with hsa | hsa | hsa <;> rcases hnt with hta | hta | hta <;>
      norm_num [hsa, hta, punctureFactor13]
  exact weighted_puncture_lower14 s t hf (d := 577/1000) (e := 748/1000) (R := 999/1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hst hs ht hcrit (by norm_num) hb

/-- Third independent exclusion: three critical points all beyond .602. -/
theorem puncture_three_outer25 {f : ℂ → ℂ} (s : Finset ℂ)
    (hf : Normalized f) (hn : s.card ≤ 3)
    (hs : ∀ z ∈ s, (602/1000 : ℝ) ≤ ‖z‖ ∧ ‖z‖ < 999/1000)
    (hcrit : ∀ z : ℂ, ‖z‖ < 999/1000 → deriv f z = 0 → z ∈ s) :
    Schlicht f (448503/1000000) := by
  have hns : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by omega
  have hb : (448503/1000000 : ℝ) < (51/100 : ℝ)*((999/1000 : ℝ)*
      (punctureFactor13 ((602/1000 : ℝ)/(999/1000)))^s.card) := by
    rcases hns with hsa | hsa | hsa | hsa <;> norm_num [hsa, punctureFactor13]
  exact puncture_lower13 s hf (d := 602/1000) (R := 999/1000)
    (by norm_num) (by norm_num) (by norm_num) hs hcrit (by norm_num) hb

/-- Finite sets covering the actual critical points, not an assumption
    about any projection or about the target radius. -/
def punctureSplit25 (f : ℂ → ℂ) (e : ℝ) (n : ℕ) : Prop :=
  ∃ s t : Finset ℂ, s.card ≤ 2 ∧ t.card ≤ n ∧ Disjoint s t ∧
    (∀ z ∈ s, (577/1000 : ℝ) ≤ ‖z‖ ∧ ‖z‖ < 999/1000) ∧
    (∀ z ∈ t, e ≤ ‖z‖ ∧ ‖z‖ < 999/1000) ∧
    (∀ z : ℂ, ‖z‖ < 999/1000 → deriv f z = 0 → z ∈ s ∨ z ∈ t)

def punctureRegion25 (f : ℂ → ℂ) : Prop :=
  punctureSplit25 f (663/1000) 1 ∨ punctureSplit25 f (748/1000) 2 ∨
  (∃ s : Finset ℂ, s.card ≤ 3 ∧
    (∀ z ∈ s, (602/1000 : ℝ) ≤ ‖z‖ ∧ ‖z‖ < 999/1000) ∧
    (∀ z : ℂ, ‖z‖ < 999/1000 → deriv f z = 0 → z ∈ s))

theorem puncture_region_disk25 {f : ℂ → ℂ} (hf : Normalized f)
    (hp : punctureRegion25 f) : Schlicht f (448503/1000000) := by
  rcases hp with hp | hp | hp
  · obtain ⟨s,t,hn,hm,hst,hs,ht,hcrit⟩ := hp
    exact puncture_two_one25 s t hf hn hm hst hs ht hcrit
  · obtain ⟨s,t,hn,hm,hst,hs,ht,hcrit⟩ := hp
    exact puncture_two_two25 s t hf hn hm hst hs ht hcrit
  · obtain ⟨s,hn,hs,hcrit⟩ := hp
    exact puncture_three_outer25 s hf hn hs hcrit

#print axioms puncture_region_disk25
#print axioms puncture_two_one25
#print axioms puncture_two_two25
#print axioms puncture_three_outer25
end BlochFresh
