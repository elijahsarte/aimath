import CrossCycleKeep
namespace Pebbling
open SimpleGraph Finset
variable {I : Type} [Fintype I] [DecidableEq I] {H : SimpleGraph I} [DecidableRel H.Adj]
  {t z : I}

structure CycleMatch (f : CrossLayers H t z) where
  b : I
  a : I
  d : I
  hb : b ∈ f.B
  ha : a ∈ f.A
  hd : d ∈ f.A
  ad : a ≠ d
  ba : H.Adj b a
  bd : H.Adj b d
  star : ∀ i ∈ f.B.erase b, H.Adj i b
  size : f.A.card ≤ f.B.card
  exitEdge : ∀ i ∈ f.B.erase b, ∃ j ∈ f.A \ {a,d}, H.Adj i j
  matchEdge : I → I
  inj : Set.InjOn matchEdge (f.B.erase b)
  edges : ∀ i ∈ f.B.erase b, matchEdge i ∈ f.A.erase a ∧ H.Adj i (matchEdge i)

theorem CycleMatch.interface {f : CrossLayers H t z} (m : CycleMatch f) :
    LongInterface H t z (f.A \ {m.a,m.d}) (f.B.erase m.b) f.A := by
  have count := card_erase_add_one m.hb
  refine ⟨f.first,f.keep m.hb m.ha m.hd m.ad m.ba m.bd m.star,?_,?_,
    f.near,fun i hi => f.far i (mem_erase.mp hi).2,sdiff_subset,by rw [count]; exact m.size,
    fun i hi => f.two i (mem_erase.mp hi).2,m.exitEdge,?_⟩
  · rw [Finset.disjoint_left]
    intro i hi bi
    have := f.members i
    simp [(mem_sdiff.mp hi).1,(mem_erase.mp bi).2] at this
  · have := f.members z
    simp only [ite_true] at this
    simp only [mem_union,mem_sdiff,mem_erase]
    split_ifs at this <;> grind
  intro X sub Y _ cover
  have part : X.image m.matchEdge ⊆ insert m.d Y := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    obtain ⟨near,edge⟩ := m.edges i (sub hi)
    by_cases eq : m.matchEdge i = m.d
    · exact mem_insert.mpr (.inl eq)
    apply mem_insert_of_mem
    apply cover i hi _ _ edge
    obtain ⟨ne,inside⟩ := mem_erase.mp near
    simp [inside,ne,eq]
  have le := card_le_card part
  rw [card_image_of_injOn (m.inj.mono sub)] at le
  exact le.trans (card_insert_le ..)

theorem CycleMatch.solve {f : CrossLayers H t z} (m : CycleMatch f)
    {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : CrossFamily G) (large : 8 ≤ Fintype.card V)
    (order : 34 ≤ Fintype.card V+f.B.card) (wide : 14 ≤ f.B.card)
    (room : 64 ≤ Fintype.card V+2*f.B.card)
    (C : Config (V × I)) (mass : Fintype.card V*Fintype.card I ≤ ∑ y,C y)
    (r : V) : Solvable (G □ H) C (r,t) := by
  have := card_erase_add_one m.hb
  rw [Nat.mul_comm] at mass
  exact h.long large m.interface (by omega) (by omega) (by omega) mass

end Pebbling
#print axioms Pebbling.CycleMatch.solve
