import DeepSize
namespace Pebbling.DeepFailure
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {r i a : V} {p : ℕ} {C : Config V} (h : DeepFailure G r p C)
include h

theorem empty (hi : 2 ≤ C i) (w : LongWay G r i a) : C a = 0 ∧ G.Adj a r := by
  obtain ⟨x,u,s⟩ := w
  exact ⟨gateway_zero h.base h.fail h.size hi (h.deep hi) (h.live i hi x u) u s,s.2.1⟩

theorem six (hi : 2 ≤ C i) : p+6 ≤ ∑ z,C z := by
  obtain ⟨a,b,c,ab,bc,ac,wb,wc,many⟩ := h.fork i (h.deep hi)
  obtain ⟨x,_,u,w⟩ := many i
  obtain ⟨ea,ar⟩ := h.empty hi (a := a) ⟨x,u,w⟩
  obtain ⟨eb,br⟩ := h.empty hi wb
  obtain ⟨ec,cr⟩ := h.empty hi wc
  have budget := empty_budget h.order h.big {a,b,c,r} (by simp [ea,eb,ec,h.zero])
  simpa [ab,bc,ac,ar.ne,br.ne,cr.ne] using budget

theorem exclusive (hi : 2 ≤ C i)
    (many : ∀ z, ∃ x, x ≠ z ∧ G.Adj i x ∧ LastTwo G r x a) :
    C i ≤ 3 ∧ ∀ j, 2 ≤ C j → LongWay G r j a → i = j := by
  have impossible (j : V) (hj : 2 ≤ C j) (w : LongWay G r j a)
      (fit : pile i 2 + pile j 2 ≤ C) : False := by
    obtain ⟨y,v,s⟩ := w
    obtain ⟨x,d,u,t⟩ := many y
    exact fork_payment h.base h.fail (h.six hi) fit (h.deep hi) (h.deep hj) d
      (h.live i hi x u) (h.live j hj y v) u v t.1 s.1 s.2.1
  constructor
  · by_contra! big
    obtain ⟨x,_,u,t⟩ := many i
    apply impossible i hi ⟨x,u,t⟩
    intro z
    by_cases e : z = i
    · subst z; simp [pile]; omega
    simp [pile,e]
  intro j hj w
  by_contra ne
  apply impossible j hj w
  intro z
  by_cases e : z = i
  · subst z; simp [pile,ne,hi]
  by_cases g : z = j
  · subst z; simp [pile,Ne.symm ne,hj]
  simp [pile,e,g]

end Pebbling.DeepFailure
#print axioms Pebbling.DeepFailure.exclusive
