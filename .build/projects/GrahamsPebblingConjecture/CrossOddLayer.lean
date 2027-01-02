import CrossOddRoute
namespace Pebbling
open SimpleGraph Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {t z : V}

theorem CrossLayers.oddResidual (f : CrossLayers G t z) (D : Config V)
    (ord : 8 ≤ Fintype.card V) (big : Fintype.card V < ceilingMass D)
    (large : Fintype.card V ≤ ∑ x,D x) (residual : CrossResidual G t D) :
    Produces G D (pile t 2) := by
  let U := f.A.filter (fun a => D a = 1)
  let X := f.A.filter (fun a => D a = 0)
  let T := f.B.filter (fun b => D b = 3)
  let P := f.B.filter (fun b => D b = 2)
  let S := f.B.filter (fun b => D b = 1)
  obtain ⟨dz,pack⟩ := residual.stock f.A f.B f.near f.two (f.split D)
    (by have := f.order; omega)
  have ueq : U ∪ X = f.A := by
    ext a
    simp only [U,X,mem_union,mem_filter]
    have : a ∈ f.A → D a ≤ 1 := fun ha => residual.near (f.near a ha)
    by_cases e : a ∈ f.A <;> simp [e] at *; omega
  have ad : Disjoint U X := by
    simp only [U,X,Finset.disjoint_left,mem_filter]
    intro a h1 h2
    omega
  have ac := card_union_of_disjoint ad
  rw [ueq] at ac
  have tp : Disjoint T P := by
    simp only [T,P,Finset.disjoint_left,mem_filter]
    intro a h1 h2
    omega
  have ts : Disjoint (T ∪ P) S := by
    simp only [T,P,S,Finset.disjoint_left,mem_union,mem_filter]
    intro a h1 h2
    omega
  have mem (b) (hb : b ∈ T ∪ P ∪ S) : b ∈ f.B ∧ 1 ≤ D b := by
    simp only [T,P,S,mem_union,mem_filter] at hb
    rcases hb with ((⟨h,e⟩|⟨h,e⟩)|⟨h,e⟩) <;> exact ⟨h,by omega⟩
  have size := card_le_card (show T ∪ P ∪ S ⊆ f.B from fun _ h => (mem _ h).1)
  rw [card_union_of_disjoint ts,card_union_of_disjoint tp] at size
  have lower := card_le_card (show T ∪ P ⊆ f.B.filter (fun b => 2 ≤ D b) by
    intro b hb
    simp only [mem_union,T,P,mem_filter] at hb ⊢
    rcases hb with ⟨h,e⟩|⟨h,e⟩ <;> exact ⟨h,by omega⟩)
  rw [card_union_of_disjoint tp] at lower
  have bounds := f.inventory residual
  let plan : CrossPlan G t z D (Fintype.card V) := by
    refine ⟨U,X,T,P,S,f.B.card,D z,by have := f.order; omega,f.wide,size,
      ts.mono_left subset_union_right,by unfold X; omega,
      fun a ha => f.near a (mem_filter.mp ha).1,fun b hb => f.far b (mem b hb).1,
      ?_,?_,?_,?_,bounds.2,bounds.1⟩
    · intro b hb
      obtain ⟨h,pos⟩ := mem b hb
      apply (f.two b h).trans
      apply card_le_card
      intro a ha
      obtain ⟨ha,ba⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨ha,residual.activate (f.far b h) ba
        (f.near a ha) dz pos⟩,ba⟩
    · rintro v hv w hw ⟨a,ha,va,wa⟩
      by_contra ne
      exact residual.separate va wa (f.near a (mem_filter.mp ha).1) ne
        (mem_filter.mp hv).2.ge (mem_filter.mp hw).2.ge
    · apply offer_pool
      intro a ha
      have av := (mem_filter.mp ha).1
      obtain ⟨b,hb,ba⟩ := f.back a av
      exact fuel_near (f.far b hb) ba (f.near a av)
    · obtain ⟨b,hb⟩ := card_pos.mp (show 0 < f.B.card by have := f.wide; omega)
      obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (f.A.filter (G.Adj b)).card by
        have := f.two b hb; omega)
      exact fuel_pure (f.far b hb) (mem_filter.mp ha).2 (f.near a (mem_filter.mp ha).1)
  apply plan.oddRoute ord big
  change D z/2 + T.card + P.card ≤ ∑ x,D x/2
  rw [f.split (fun x => D x/2)]
  have pairs : (T ∪ P).card ≤ ∑ x ∈ f.B,D x/2 := by
    have sub : T ∪ P ⊆ f.B := fun b hb => (mem b (mem_union.mpr (.inl hb))).1
    apply le_trans _ (sum_le_sum_of_subset sub)
    simpa using sum_le_sum (s := T ∪ P) (fun b hb => show 1 ≤ D b/2 by
      simp only [T,P,mem_union,mem_filter] at hb
      omega)
  rw [card_union_of_disjoint tp] at pairs
  omega

end Pebbling
#print axioms Pebbling.CrossLayers.oddResidual
