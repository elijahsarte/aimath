import CrossExactEight
import CrownCube
import PartnerRules

namespace Pebbling
open SimpleGraph Finset
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph I} [DecidableRel H.Adj]
    {t z : I}

theorem CrossLayers.cubeVia (f : CrossLayers H t z)
    (S : Finset I) (ht : t ∈ S) (hz : z ∈ S)
    (embed : crown (Bool × Bool) →g H.induce (S : Set I))
    (bij : Function.Bijective embed)
    (escape : ∀ b ∈ f.B, b ∉ S → ∃ a ∈ f.A, a ∉ S ∧ H.Adj b a) :
    OddPartner H t (Fintype.card I) := by
  have outside (i : I) (hi : i ∉ S) (no : ¬ H.Adj i t) : i ∈ f.B := by
    have nt : t ≠ i := fun e => hi (e ▸ ht)
    have nz : z ≠ i := fun e => hi (e ▸ hz)
    have na : i ∉ f.A := fun ha => no (f.near i ha)
    by_contra nb
    have := f.split (pile i 1)
    simp [pile,nt,nz,na,nb] at this
  apply OddPartner.extend_order S ht
  · intro i hi no
    have out := mem_compl.mp hi
    obtain ⟨a,ma,missing,edge⟩ := escape i (outside i out no) out
    exact ⟨a,mem_compl.mpr missing,edge,f.near a ma⟩
  · intro i hi
    by_cases edge : H.Adj i t
    · exact ⟨t,ht,edge⟩
    exact ⟨z,hz,(f.far i (outside i hi edge)).symm⟩
  obtain ⟨u,hu⟩ := bij.surjective ⟨t,ht⟩
  have card : Fintype.card S = 8 := by
    exact (Fintype.card_congr (Equiv.ofBijective embed bij)).symm.trans (by decide)
  rw [card,← hu]
  intro W _ _ K r p b
  exact OddPartner.map (crown_four_partner u) embed bij b

theorem CrossLayers.cube (f : CrossLayers H t z)
    (S : Finset I) (ht : t ∈ S) (hz : z ∈ S)
    (embed : crown (Bool × Bool) →g H.induce (S : Set I))
    (bij : Function.Bijective embed)
    (escape : ∀ b ∈ f.B, b ∉ S → (f.A ∩ S).card < (f.A.filter (H.Adj b)).card) :
    OddPartner H t (Fintype.card I) := by
  apply f.cubeVia S ht hz embed bij
  intro i hi out
  obtain ⟨a,ha,missing⟩ := not_subset.mp (mt card_le_card (not_le.mpr (escape i hi out)))
  obtain ⟨ma,edge⟩ := mem_filter.mp ha
  exact ⟨a,ma,fun h => missing (mem_inter.mpr ⟨ma,h⟩),edge⟩

def CubeLayers (H : SimpleGraph I) [DecidableRel H.Adj] (t : I) : Prop :=
  ∃ (z : I) (f : CrossLayers H t z) (S : Finset I),
    t ∈ S ∧ z ∈ S ∧
    (∃ embed : crown (Bool × Bool) →g H.induce (S : Set I), Function.Bijective embed) ∧
    ∀ b ∈ f.B, b ∉ S → ∃ a ∈ f.A, a ∉ S ∧ H.Adj b a

theorem CrossFamily.exact_cube [Nonempty V] [Nonempty I]
    (h : CrossFamily G) (large : 8 ≤ Fintype.card V)
    (cover : ∀ t, RootCodegree H t 2 ∨ CubeLayers H t) :
    HasPebblingNumber (G □ H) (Fintype.card V * Fintype.card I) := by
  apply h.exact_partner_eight large
  intro i
  rcases cover i with deg | ⟨w,f,S,hi,hw,⟨embed,bij⟩,escape⟩
  · intro W _ _ K r p b
    rw [Nat.mul_comm]
    exact ⟨two_ways_product b.one b.two deg.ways, two_ways_odd b.one b.two deg.ways⟩
  exact f.cubeVia S hi hw embed bij escape

end Pebbling
#print axioms Pebbling.CrossLayers.cubeVia
#print axioms Pebbling.CrossFamily.exact_cube
