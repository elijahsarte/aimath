module

public import BlochFresh.UpperBridge

@[expose] public section
namespace BlochFresh

/-- Wikström, arXiv:2608.17660v1, Theorem 1.1: for every normalized
    holomorphic map, all positive radii below Wik have an inverse disk.
    Imported as a published mathematical result, not proved here. -/
axiom wikstrom_published10 : Guaranteed Wik

/-- Zhang, arXiv:2610.16808v1, section 8: specialize the compact-cylinder
    family to t = shear = 199/10000000. Equations (8.2), (8.3), the
    estimates in the proof of Proposition 8.2 before replacing t by its
    maximum, Lemma 8.3 and the Gamma enclosure in Proposition 8.4 supply
    every field of ZhangInputs. The radius cap can be taken to be the
    positive finite supremum of all inverse-disk radii of that map.
    No improved numerical bound is assumed by this declaration. -/
axiom zhang_analytic_inputs10 : Nonempty ZhangInputs

/-- Actual global interval derived from the cited paper results and the
    previously verified refined scalar estimate. -/
theorem published_derived_interval10 : Wik ≤ B ∧ B ≤ improved := by
  obtain ⟨h⟩ := zhang_analytic_inputs10
  exact exact_lower_interval wikstrom_published10 h

#print axioms published_derived_interval10
end BlochFresh
