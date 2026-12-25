import OrderWave
import WaveSend
namespace Pebbling
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {r i a b x y : V} {U P C : Config V}

theorem order_fork
    (base : ∀ D : Config V, Fintype.card V ≤ ∑ z,D z → Solvable G D r)
    (w : LastTwo G r x a) (s : LastTwo G r y b)
    (deep : Deep G r i) (ix : G.Adj i x) (iy : G.Adj i y) (xy : x ≠ y)
    (A : Finset V) (card : A.card ≤ 3)
    (cover : ∀ z ∈ A, LastTwo G r x z ∨ LastTwo G r y z)
    (full : ∀ z, z ≠ r → z ∉ A → 0 < P z)
    (source : 2 ≤ P i) (count : (∑ z,U z) = 4)
    (left : ∀ z, 0 < U z → G.Adj z x)
    (right : ∀ z, 0 < U z → G.Adj z y)
    (stock : P+(U+U) ≤ C) : Produces G C (pile r 2) := by
  by_contra fail
  have adj (z) (hz : z ∈ A) : G.Adj z r :=
    (cover z hz).elim (fun g => g.2.1) (fun g => g.2.1)
  have ia : i ∉ A := fun h => deep.2.1 (adj i h)
  have ra : r ∉ A := fun h => (adj r h).ne rfl
  have xr : x ≠ r := fun e => deep.2.1 (e ▸ ix)
  have yr : y ≠ r := fun e => deep.2.1 (e ▸ iy)
  have xa : x ∉ A := fun h => w.2.2 (adj x h)
  have yb : y ∉ A := fun h => s.2.2 (adj y h)
  let X : Finset V := {x,y}
  let Q := P-(pile x 1+pile y 1)
  have live := full
  have qi : Produces G Q (pile i 2) := by
    apply Produces.of_le
    intro z
    by_cases e : z = i
    · subst z; simp [Q,pile,ix.ne,iy.ne,source]
    simp [pile,e]
  have sub : Q ≤ P := fun z => Nat.sub_le _ _
  have init := (Produces.of_le sub).trans qi
  have split : Q+(pile x 1+pile y 1) = P := by
    ext z
    apply Nat.sub_add_cancel
    by_cases e : z = x
    · subst z; simp [pile,xy]; exact full x xr xa
    by_cases g : z = y
    · subst z; simp [pile,xy.symm]; exact full y yr yb
    simp [pile,e,g]
  have no : ¬ Solvable G P r := by
    intro yes
    have moves := wave_send left
    rw [count] at moves
    have hit := yes.add (moves.trans (wave_four w))
    rw [RootTree.join_pile] at hit
    exact fail ((Produces.of_le stock).trans hit)
  have stop (z) (hz : z ∈ A) : ¬ Solvable G Q z := by
    intro yes
    rw [← split,add_comm Q,add_right_comm (pile x 1+pile y 1)] at stock
    rcases cover z hz with zx|zy
    · have step := ((Produces.of_le (le_refl (pile x 1+pile y 1))).add
        (wave_divide count left right)).add yes
      exact fail ((Produces.of_le stock).trans (step.trans (wave_finish zx s)))
    rw [add_comm (pile x 1)] at stock
    have step := ((Produces.of_le (le_refl (pile y 1+pile x 1))).add
      (wave_divide count right left)).add yes
    exact fail ((Produces.of_le stock).trans (step.trans (wave_finish zy w)))
  have cut : WaveCut G r A X P Q := by
    refine ⟨?_,?_,live,?_,?_,sub,no,stop⟩
    · simp [X,ra,xr.symm,yr.symm]
    · simp [X,xa,yb]
    · intro v ne out off
      simp [X] at off
      simpa [Q,pile,off.1,off.2] using live v ne out
    intro v hv
    apply wave_edge _ (live v (fun e => by subst v; simp [X,xr.symm,yr.symm] at hv)
      (disjoint_right.mp (show Disjoint A X by simp [X,xa,yb]) hv)) init
    simp [X] at hv
    rcases hv with rfl|rfl <;> assumption
  apply cut.limit_order _ _ qi base
  · have c2 : X.card ≤ 2 := card_le_two
    omega
  simp [X,deep.1,ia,ix.ne,iy.ne]

end Pebbling
#print axioms Pebbling.order_fork
