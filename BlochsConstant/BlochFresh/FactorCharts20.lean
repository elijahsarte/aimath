module

public import BlochFresh.RawShear19

@[expose] public section
open Set Filter
open scoped Topology
noncomputable section
namespace BlochFresh

/-- Transfer a continuous inverse chart of the unfactored deformation G
    to the holomorphic factor H, with K the source reparametrization.
    All inverse relations are only required on the indicated domains. -/
theorem factor_chart20 {G H K L h : ℂ → ℂ} {T : Set ℂ} {z : ℂ}
    (hz : z ∈ unitDisk) (hK : ContinuousOn K unitDisk)
    (hfact : ∀ x ∈ unitDisk, H (K x) = G x)
    (hmap : MapsTo K unitDisk unitDisk) (hh : ContinuousOn h T)
    (hm : MapsTo h T unitDisk) (hi : ∀ y ∈ T, G (h y) = y)
    (hs : h (G z) = z) (hL : ∀ x ∈ unitDisk, L (K x) = x) :
    ContinuousOn (K ∘ h) T ∧ MapsTo (K ∘ h) T unitDisk ∧
    (∀ y ∈ T, H ((K ∘ h) y) = y) ∧ (K ∘ h) (H (K z)) = K z ∧
    (∀ y ∈ T, L ((K ∘ h) y) = h y) := by
  refine ⟨hK.comp hh hm, hmap.comp hm, ?_, ?_, ?_⟩
  · intro y hy
    exact (hfact (h y) (hm hy)).trans (hi y hy)
  · rw [hfact z hz]
    exact congrArg K hs
  · intro y hy
    exact hL (h y) (hm hy)

/-- For the actual holomorphic factor, a critical vertex follows from
    raw branching and the disk reparametrization, not a derivative formula. -/
theorem factored_critical20 {G H K L : ℂ → ℂ} {z : ℂ}
    (hz : z ∈ unitDisk) (hH : DifferentiableOn ℂ H unitDisk)
    (hK : ContinuousOn K unitDisk) (hm : MapsTo K unitDisk unitDisk)
    (hf : ∀ x ∈ unitDisk, H (K x) = G x)
    (hl : ∀ x ∈ unitDisk, L (K x) = x)
    (hb : LocalBranching17 G z) : deriv H (K z) = 0 := by
  have hn := Metric.isOpen_ball.mem_nhds hz
  have hk := (hK z hz).continuousAt hn
  have he : ∀ᶠ x in 𝓝 z, H (K x) = G x ∧ L (K x) = x := by
    filter_upwards [hn] with x hx
    exact ⟨hf x hx, hl x hx⟩
  exact critical_of_local_branching17 hH (hm hz) (branching_transfer17 G H K L z hk he hb)

/-- Derive the global cap of H entirely from the pre-factor face charts.
    In particular no separate global cap or criticality axiom for H is used. -/
theorem cap_from_raw_faces20 {G H K L : ℂ → ℂ} {R : ℝ}
    (hH : DifferentiableOn ℂ H unitDisk) (hR : 0 ≤ R)
    (hK : ContinuousOn K unitDisk) (hm : MapsTo K unitDisk unitDisk)
    (hLm : MapsTo L unitDisk unitDisk)
    (hf : ∀ x ∈ unitDisk, H (K x) = G x)
    (hl : ∀ x ∈ unitDisk, L (K x) = x)
    (hr : ∀ x ∈ unitDisk, K (L x) = x)
    (faces : ∀ z ∈ unitDisk, ∃ (T : Set ℂ) (h : ℂ → ℂ) (a b c o : ℂ) (u v : ℝ),
      Convex ℝ T ∧ G z ∈ T ∧ a ∈ T ∧ b ∈ T ∧ c ∈ T ∧
      0 ≤ u ∧ 0 ≤ v ∧ u+v ≤ 1 ∧ G z = a+(u : ℂ)*(b-a)+(v : ℂ)*(c-a) ∧
      dist o a ≤ R ∧ dist o b ≤ R ∧ dist o c ≤ R ∧ ContinuousOn h T ∧
      (∀ y ∈ T, G (h y) = y) ∧ h (G z) = z ∧ MapsTo h T unitDisk ∧
      LocalBranching17 G (h a) ∧ LocalBranching17 G (h b) ∧ LocalBranching17 G (h c)) : RadiusCap H R := by
  apply radius_cap_from_triangular_faces hH hR
  intro x hx
  have hz := hLm hx
  obtain ⟨T,h,a,b,c,o,u,v,hT,hzT,ha,hb,hc,hu,hv,huv,he,hoa,hob,hoc,hh,hi,hs,hmap,ba,bb,bc⟩ := faces (L x) hz
  have hval : H x = G (L x) := by
    rw [← hf (L x) hz, hr x hx]
  obtain ⟨hcont,_,hinv,hseed,_⟩ := factor_chart20 hz hK hf hm hh hmap hi hs hl
  rw [hr x hx] at hseed
  have hxT : H x ∈ T := by rw [hval]; exact hzT
  have hca : deriv H (K (h a)) = 0 :=
    factored_critical20 (G := G) (H := H) (K := K) (L := L) (z := h a)
      (hmap ha) hH hK hm hf hl ba
  have hcb : deriv H (K (h b)) = 0 :=
    factored_critical20 (G := G) (H := H) (K := K) (L := L) (z := h b)
      (hmap hb) hH hK hm hf hl bb
  have hcc : deriv H (K (h c)) = 0 :=
    factored_critical20 (G := G) (H := H) (K := K) (L := L) (z := h c)
      (hmap hc) hH hK hm hf hl bc
  exact ⟨T,K ∘ h,a,b,c,o,u,v,hT,hxT,ha,hb,hc,hu,hv,huv,hval.trans he,
    hoa,hob,hoc,hcont,hinv,hseed,hca,hcb,hcc⟩

#print axioms factor_chart20
#print axioms factored_critical20
#print axioms cap_from_raw_faces20
end BlochFresh
