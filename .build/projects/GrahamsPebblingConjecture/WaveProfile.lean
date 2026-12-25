import WaveForce
namespace Pebbling
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {r i x a b : V} {C : Config V}

theorem LongFailure.shared (h : LongFailure G r (Fintype.card V+1) C)
    (size : Fintype.card V+1+6 ≤ ∑ z,C z)
    (hi : 2 ≤ C i) (e : G.Adj i x) (w : LastTwo G r x a)
    (j) (hj : 2 ≤ C j) (way : LongWay G r j a) : G.Adj j x := by
  by_cases same : i = j
  · exact same ▸ e
  obtain ⟨y,v,z⟩ := way
  by_cases eq : x = y
  · exact eq.symm ▸ v
  exfalso
  apply fork_payment h.base h.fail size _ (h.deep hi) (h.deep hj) eq
    (h.live i hi x e) (h.live j hj y v) e v w.1 z.1 w.2.1
  intro k
  by_cases id : k = i
  · subst k; simp [pile,same,hi]
  by_cases jd : k = j
  · subst k; simp [pile,Ne.symm same,hj]
  simp [pile,id,jd]

theorem LongFailure.three_zeros (h : LongFailure G r (Fintype.card V+1) C)
    (ways : TwoLong G r) (hi : 2 ≤ C i) (ab : a ≠ b)
    (wa : LongWay G r i a) (wb : LongWay G r i b) :
    (∑ z,C z) = Fintype.card V+7 ∧ ∀ z, C z = 0 ↔ z = r ∨ z = a ∨ z = b := by
  have := h.floor
  obtain ⟨ea,ar⟩ := h.vacant (by omega) hi wa
  obtain ⟨eb,br⟩ := h.vacant (by omega) hi wb
  have up := h.short ways
  have low := slack_budget h.big {a,b,r} (by simp [ea,eb,h.root])
  simp [ar.ne,br.ne,ab] at low
  refine ⟨by omega,?_⟩
  intro z
  constructor
  · intro zero
    by_contra! ne
    have cap := slack_budget h.big {z,a,b,r} (by simp [ea,eb,h.root,zero])
    simp [ar.ne,br.ne,ab,ne.1,ne.2.1,ne.2.2] at cap
    omega
  rintro (rfl|rfl|rfl) <;> first | exact h.root | assumption

theorem LongFailure.both (h : LongFailure G r (Fintype.card V+1) C)
    (ways : TwoLong G r)
    (zeros : ∀ z, C z = 0 ↔ z = r ∨ z = a ∨ z = b)
    (j) (hj : 2 ≤ C j) : LongWay G r j a := by
  have := h.floor
  have choice (z) (p : LongWay G r j z) : z = a ∨ z = b := by
    obtain ⟨zero,e⟩ := h.vacant (by omega) hj p
    exact ((zeros z).mp zero).resolve_left e.ne
  obtain ⟨u,v,uv,x,y⟩ := ways j (h.deep hj)
  rcases choice u x with eq|eq
  · exact eq ▸ x
  rcases choice v y with f|f
  · exact f ▸ y
  exact (uv (eq.trans f.symm)).elim

end Pebbling
#print axioms Pebbling.LongFailure.three_zeros
