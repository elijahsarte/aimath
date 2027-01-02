module

public import BlochFresh.ContourInverse
public import BlochFresh.StructuralLower

@[expose] public section
open Set
open scoped BigOperators
noncomputable section
namespace BlochFresh

/-- Explicit interface for the still-missing polygonal argument principle.
    `count` is the winding number of the image of the positive boundary of U.
    Stability is needed only for perturbations smaller than the distance to zero.
    This structure is not an axiom; no inhabitant is postulated. -/
structure ContourPrinciple (U C : Set ℂ) where
  degree : (ℂ → ℂ) → ℤ
  stable : ∀ p q : ℂ → ℂ, ContinuousOn p C → ContinuousOn q C →
    (∀ z ∈ C, ‖q z - p z‖ < ‖p z‖) → degree p = degree q
  roots : ∀ f : ℂ → ℂ, (∀ z ∈ U ∪ C, AnalyticAt ℂ f z) →
    (∀ z ∈ C, f z ≠ 0) → degree f = 1 →
    ∃ (S : Finset ℂ) (m : ℂ → ℕ),
      (∀ z, z ∈ S ↔ z ∈ U ∧ f z = 0) ∧
      (∀ z ∈ S, 0 < m z) ∧
      (∀ z ∈ S, m z = 1 → deriv f z ≠ 0) ∧ (∑ z ∈ S, m z = 1)

/-- A single prototype certifies a whole neighborhood of functions and every
    point of the target disk; no derivative positivity is used. -/
theorem contour_certificate {U C : Set ℂ} (P : ContourPrinciple U C)
    {f p : ℂ → ℂ} {c : ℂ} {R e : ℝ}
    (hR : 0 < R) (hU : IsOpen U) (hsub : U ⊆ unitDisk)
    (ha : ∀ z ∈ U ∪ C, AnalyticAt ℂ f z)
    (hp : ContinuousOn p C)
    (hdeg : P.degree (fun z => p z - c) = 1)
    (hm : ∀ z ∈ C, R + e < ‖p z - c‖)
    (he : ∀ z ∈ C, ‖f z - p z‖ ≤ e) : Schlicht f R := by
  apply schlicht_of_simpleFibers hR hU hsub (fun z hz => ha z (Or.inl hz))
  intro w hw
  have hw' : ‖w-c‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hw
  have hpert : ∀ z ∈ C, ‖(f z-w)-(p z-c)‖ < ‖p z-c‖ := by
    intro z hz
    have h := norm_sub_le (f z-p z) (w-c)
    have hid : (f z-w)-(p z-c) = (f z-p z)-(w-c) := by ring
    rw [hid]
    linarith [hm z hz, he z hz]
  have hn : ∀ z ∈ C, f z-w ≠ 0 := by
    intro z hz hzero
    have h := hpert z hz
    rw [hzero, zero_sub, norm_neg] at h
    exact (lt_irrefl _ h)
  have hfc : ContinuousOn f C := fun z hz => (ha z (Or.inr hz)).continuousAt.continuousWithinAt
  have hd := P.stable (fun z => p z-c) (fun z => f z-w)
    (hp.sub continuousOn_const) (hfc.sub continuousOn_const) hpert
  have hf : ∀ z ∈ U ∪ C, AnalyticAt ℂ (fun x => f x-w) z := by
    intro z hz
    exact (ha z hz).sub analyticAt_const
  obtain ⟨S,m,hs,hpos,hsimp,ht⟩ := P.roots _ hf hn (hd.symm.trans hdeg)
  apply simpleFiber_of_count f U w S m
  · intro z
    simpa [sub_eq_zero] using hs z
  · exact hpos
  · intro z hz h1
    have h := hsimp z hz h1
    have hder : HasDerivAt (fun x => f x-w) (deriv f z) z := by
      exact (ha z (Or.inl ((hs z).mp hz).1)).hasStrictDerivAt.hasDerivAt.sub_const w
    rwa [hder.deriv] at h
  · exact ht

/-- Finite cover promotion: no sample can be substituted for a coverage proof. -/
theorem guaranteed_of_finite_cover {ι : Type*} (S : Finset ι)
    (region : ι → Set (ℂ → ℂ)) (R : ℝ) (_hR : 0 < R)
    (cover : ∀ f, Normalized f → ∃ i ∈ S, f ∈ region i)
    (localCert : ∀ i ∈ S, ∀ f ∈ region i, Schlicht f R) : Guaranteed R := by
  intro f hf r hr hlt
  obtain ⟨i, hi, hfi⟩ := cover f hf
  exact schlicht_shrink (localCert i hi f hfi) hr (le_of_lt hlt)

/-- Compactness really gives a finite certificate collection, for any topology
    in which the family is compact and the certified neighborhoods are open.
    Instantiating with the compact-open normalized derivative class is pending. -/
theorem compact_certificate_cover {α ι : Type*} [TopologicalSpace α]
    (K : Set α) (hK : IsCompact K) (F : α → ℂ → ℂ)
    (V : ι → Set α) (R : ℝ) (hopen : ∀ i, IsOpen (V i))
    (hcover : K ⊆ ⋃ i, V i)
    (hcert : ∀ i a, a ∈ V i → Schlicht (F a) R) :
    ∃ S : Finset ι, ∀ a ∈ K, ∃ i ∈ S, a ∈ V i ∧ Schlicht (F a) R := by
  obtain ⟨S, hS⟩ := hK.elim_finite_subcover V hopen hcover
  refine ⟨S, ?_⟩
  intro a ha
  have hm := hS ha
  simp only [Set.mem_iUnion] at hm
  obtain ⟨i, hi, hva⟩ := hm
  exact ⟨i, hi, hva, hcert i a hva⟩

#print axioms contour_certificate
#print axioms guaranteed_of_finite_cover
#print axioms compact_certificate_cover
end BlochFresh
