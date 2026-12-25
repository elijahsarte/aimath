import CrossTight
namespace Pebbling
open Finset SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : Config V} {t z : V}

theorem CrossLayers.last (f : CrossLayers G t z)
    (size : Fintype.card V+3 = ∑ x,D x) (low : (∑ x,D x/2) ≤ 2)
    (zero : D t = 0) (near : ∀ a, G.Adj a t → D a ≤ 1)
    (far : ∀ b a, G.Adj b a → G.Adj a t → D b ≤ 1) :
    Produces G D (pile t 2) := by
  have la := sum_le_sum (s := f.A) fun a ha => near a (f.near a ha)
  have lb := sum_le_sum (s := f.B) (fun b hb => show D b ≤ 1 by
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (f.A.filter (G.Adj b)).card by
      have := f.two b hb; omega)
    exact far b a (mem_filter.mp ha).2 (f.near a (mem_filter.mp ha).1))
  simp at la lb
  have heavy : 5 ≤ D z := by
    have := f.order
    have := f.split D
    omega
  obtain ⟨b,hb,c,hc,bc⟩ := one_lt_card.mp f.wide
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (f.A.filter (G.Adj b)).card by
    have := f.two b hb; omega)
  obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp (f.two c hc)
  obtain ⟨d,hd,ad⟩ : ∃ d ∈ f.A.filter (G.Adj c), a ≠ d := by
    by_cases e : a = u
    · exact ⟨v,hv,e.symm ▸ uv⟩
    exact ⟨u,hu,e⟩
  have chain (i j : V) (hi : i ∈ f.B) (hj : j ∈ f.A.filter (G.Adj i)) :
      Produces G (pile z 2 + pile i 1 + pile j 1) (pile t 1) := by
    have move := (fuel_branch (f.far i hi) (mem_filter.mp hj).2 (i:=1) (j:=1) rfl).add
      (Produces.of_le (le_refl (pile j 1)))
    rw [fuel_join] at move
    exact move.trans (.move (f.near j (mem_filter.mp hj).1))
  have both := (chain b a hb ha).add (chain c d hc hd)
  rw [fuel_join t] at both
  refine (Produces.of_le ?_).trans both
  intro x
  have eq := f.split (fun v => if x=v then 1 else 0)
  simp at eq
  have qa : pile a 1 x + pile d 1 x ≤ if x ∈ f.A then 1 else 0 := by
    by_cases e : x = a
    · subst x; simp [pile,ad,(mem_filter.mp ha).1]
    by_cases g : x = d
    · subst x; simp [pile,e,(mem_filter.mp hd).1]
    simp [pile,e,g]
  have qb : pile b 1 x + pile c 1 x ≤ if x ∈ f.B then 1 else 0 := by
    by_cases e : x = b
    · subst x; simp [pile,bc,hb]
    by_cases g : x = c
    · subst x; simp [pile,e,hc]
    simp [pile,e,g]
  simp only [Pi.add_apply]
  by_cases xz : x=z
  · rw [show pile z 2 x = 2 by simp [pile,xz]]
    subst x
    simp at eq
    omega
  rw [show pile z 2 x = 0 by simp [pile,xz]]
  by_cases xt : x=t
  · subst x; simp at eq
    omega
  have := (tight_full size low zero x xt).1
  omega

end Pebbling
#print axioms Pebbling.CrossLayers.last
