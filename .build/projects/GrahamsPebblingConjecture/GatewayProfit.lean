import JointStock

namespace Pebbling.Row.Frame
open SimpleGraph
variable {I : Type*} [DecidableEq I] {H : SimpleGraph I} {t : I} (f : Frame H t)

theorem withdraw (C P : Config I) (k : ℕ) (fit : P ≤ C) (empty : P t = 0)
    (pay : Produces H P (pile t k)) :
    ∃ D, Produces H C D ∧ f.weight D+f.off P = f.weight C+4*k ∧
      ∀ z, z ≠ t → D z+P z = C z := by
  let R := C-P
  have split : R+P = C := by ext z; exact Nat.sub_add_cancel (fit z)
  have hit := (Produces.of_le (le_refl R)).add pay
  rw [split] at hit
  refine ⟨_,hit,?_,?_⟩
  · have add := f.weight_add R P
    rw [split,show f.weight P = f.off P by simp [weight,empty]] at add
    rw [f.weight_add,show f.weight (pile t k) = 4*k by
      simp [weight,off,pile,f.atgt.ne,f.it,f.jt,f.bt.ne]]
    omega
  intro z ne
  simpa [pile,ne] using congrFun split z

theorem gateway_pay (C : Config I) (z : I) (side : z = f.a ∨ z = f.b)
    (pair : 2 ≤ C z) :
    ∃ D, Produces H C D ∧ f.weight C+C z/2+f.joint D ≤ f.weight D := by
  have edge : H.Adj z t := by rcases side with rfl|rfl; exact f.atgt; exact f.bt
  let k := C z/2
  have fit : pile z (2*k) ≤ C := by
    intro w
    by_cases h : w = z
    · simp [pile,h,k]; omega
    simp [pile,h]
  obtain ⟨D,move,cost,delta⟩ := f.withdraw C _ k fit (by simp [pile,edge.ne.symm])
    (Produces.pairs edge k)
  rw [f.delta z edge.ne] at cost
  have low := delta z edge.ne
  rw [show pile z (2*k) z = 2*k by simp [pile]] at low
  refine ⟨D,move,?_⟩
  have cap : f.joint D ≤ D z := by
    unfold joint
    rcases side with rfl|rfl <;> omega
  unfold k at *
  omega

theorem short_pay (C : Config I) (z w : I) (side : z = f.a ∨ z = f.b)
    (edge : H.Adj w z) (away : w ≠ t) (one : C z = 1) (pair : 2 ≤ C w) :
    ∃ D, Produces H C D ∧ f.weight C+1+f.joint D ≤ f.weight D := by
  have last : H.Adj z t := by rcases side with rfl|rfl; exact f.atgt; exact f.bt
  have fit : pile z 1 + pile w 2 ≤ C := by
    intro v
    by_cases a : v = z
    · simp [pile,a,edge.ne.symm,one]
    by_cases b : v = w <;> simp [pile,a,b,edge.ne,pair]
  have pay := (Produces.of_le (G := H) (le_refl (pile z 1))).add (Produces.move edge)
  rw [RootTree.join_pile] at pay
  obtain ⟨D,move,cost,delta⟩ := f.withdraw C _ 1 fit (by simp [pile,last.ne.symm,away.symm])
    (pay.trans (Produces.move last))
  rw [f.off_add,f.delta z last.ne,f.delta w away] at cost
  have low := delta z last.ne
  simp [pile,edge.ne.symm,one] at low
  refine ⟨D,move,?_⟩
  unfold joint
  rcases side with rfl|rfl <;> omega

end Pebbling.Row.Frame
