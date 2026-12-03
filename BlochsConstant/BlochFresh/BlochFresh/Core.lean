module

public import Mathlib

@[expose] public section
noncomputable section

namespace BlochFresh

abbrev unitDisk : Set ℂ := Metric.ball 0 1

def Normalized (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f unitDisk ∧ f 0 = 0 ∧ deriv f 0 = 1

/-- A holomorphic right inverse on a target disk, not merely image containment. -/
def Schlicht (f : ℂ → ℂ) (r : ℝ) : Prop :=
  0 < r ∧ ∃ (w : ℂ) (g : ℂ → ℂ),
    DifferentiableOn ℂ g (Metric.ball w r) ∧
    Set.MapsTo g (Metric.ball w r) unitDisk ∧
    ∀ z ∈ Metric.ball w r, f (g z) = z

/-- Downward-closed definition avoids using a real supremum of an unbounded
    set of radii for an individual function. -/
def Guaranteed (L : ℝ) : Prop :=
  ∀ f : ℂ → ℂ, Normalized f → ∀ r : ℝ, 0 < r → r < L → Schlicht f r

def RadiusCap (f : ℂ → ℂ) (U : ℝ) : Prop :=
  ∀ r : ℝ, Schlicht f r → r ≤ U

def UpperWitness (U : ℝ) : Prop :=
  ∃ f : ℂ → ℂ, Normalized f ∧ RadiusCap f U

noncomputable def B : ℝ := sSup {L : ℝ | Guaranteed L}

 theorem guaranteed_mono {l L : ℝ} (h : Guaranteed L) (hl : l ≤ L) : Guaranteed l := by
  intro f hf r hr hrl
  exact h f hf r hr (lt_of_lt_of_le hrl hl)

 theorem guaranteed_zero : Guaranteed 0 := by
  intro f hf r hr hlt
  exact False.elim ((not_lt_of_ge (le_of_lt hr)) hlt)

 theorem witness_mono {U V : ℝ} (h : UpperWitness U) (huv : U ≤ V) : UpperWitness V := by
  obtain ⟨f, hf, hc⟩ := h
  exact ⟨f, hf, fun r hr => le_trans (hc r hr) huv⟩

 theorem lower_le_upper {L U : ℝ} (hL : Guaranteed L) (hU : UpperWitness U)
    (h0 : 0 ≤ U) : L ≤ U := by
  by_contra! h
  obtain ⟨f, hf, hc⟩ := hU
  have hp : 0 < (L + U) / 2 := by linarith
  have hlt : (L + U) / 2 < L := by linarith
  have hb := hc ((L + U) / 2) (hL f hf _ hp hlt)
  linarith

 theorem global_interval {L U : ℝ} (hL : Guaranteed L) (hU : UpperWitness U)
    (h0 : 0 ≤ U) : L ≤ B ∧ B ≤ U := by
  have hbound : ∀ x ∈ {l : ℝ | Guaranteed l}, x ≤ U := by
    intro x hx
    exact lower_le_upper hx hU h0
  have hb : BddAbove {l : ℝ | Guaranteed l} := ⟨U, hbound⟩
  have hn : {l : ℝ | Guaranteed l}.Nonempty := ⟨0, guaranteed_zero⟩
  unfold B
  exact ⟨le_csSup hb hL, csSup_le hn hbound⟩

end BlochFresh
