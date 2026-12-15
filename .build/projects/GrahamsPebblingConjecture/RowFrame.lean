import PentagonDemand

namespace Pebbling.Row
open Finset SimpleGraph
variable {V I : Type*} [DecidableEq V] [DecidableEq I] {G : SimpleGraph V}
    {H : SimpleGraph I} {t : I}

structure Frame (H : SimpleGraph I) (t : I) where
  a : I
  i : I
  j : I
  b : I
  ia : H.Adj i a
  atgt : H.Adj a t
  ij : H.Adj i j
  jb : H.Adj j b
  bt : H.Adj b t
  it : i ≠ t
  ib : i ≠ b
  aj : a ≠ j
  ab : a ≠ b
  jt : j ≠ t
  cover : ∀ x, x = t ∨ x = a ∨ x = i ∨ x = j ∨ x = b

namespace Frame
variable (f : Frame H t)
def off (C : Config I) := C f.a + C f.i + C f.j + C f.b
def near (C : Config I) := C f.a + C f.b
def quota (C : Config I) := (f.off C - 1)/4

omit [DecidableEq I] in
theorem bounds (C : Config I) :
    4*f.quota C ≤ f.off C ∧ f.off C ≤ 4*f.quota C+4 := by
  unfold quota; omega

theorem route (C : Config I) {k : ℕ} (ok : k = 0 ∨ 4*k < f.off C) :
    Produces H C (pile t (C t+k)) := by
  apply route_bound f.ia f.atgt f.ij f.jb f.bt f.it f.ib f.aj f.ab f.jt f.cover
  have lim := cross_choice (C f.a) (C f.i) (C f.j) (C f.b)
  unfold off at ok
  unfold optimum straight
  rcases lim with h|⟨hy,h⟩|⟨hx,h⟩
  · omega
  · unfold across; rw [ite_eq_left hy]; omega
  unfold across; rw [ite_eq_left hx]; omega

theorem regular (C : Config I) : Produces H C (pile t (C t+f.quota C)) := by
  apply f.route C
  unfold quota
  omega

theorem add_far (C : Config I) (hi : C f.i = 1) (hj : C f.j = 1)
    (single : f.near C = 1) (z : I) (hz : z = f.i ∨ z = f.j) :
    Produces H (C + pile z 1) (pile t (C t+1)) := by
  apply route_bound f.ia f.atgt f.ij f.jb f.bt f.it f.ib f.aj f.ab f.jt f.cover
  unfold near at single
  have h : (C f.a = 1 ∧ C f.b = 0) ∨ (C f.a = 0 ∧ C f.b = 1) := by omega
  rcases h with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rcases hz with rfl|rfl <;>
    simp [pile,hi,hj,ha,hb,f.it.symm,f.jt.symm,f.ij.ne,f.ij.ne.symm,
      f.ia.ne.symm,f.ib.symm,f.aj,f.jb.ne.symm,optimum,straight,across,arm]

theorem delta (z : I) (hz : z ≠ t) (k : ℕ) : f.off (pile z k) = k := by
  rcases f.cover z with h|rfl|rfl|rfl|rfl
  · exact (hz h).elim
  all_goals simp [off,pile,f.ia.ne,f.ia.ne.symm,f.ij.ne,f.ij.ne.symm,f.jb.ne,
    f.jb.ne.symm,f.ib,f.ib.symm,f.aj,f.aj.symm,f.ab,f.ab.symm]

omit [DecidableEq I] in
theorem off_add (C D : Config I) : f.off (C+D) = f.off C + f.off D := by
  simp only [off,Pi.add_apply]
  omega

theorem donor (C : Config I) (large : 4*f.quota C+3 ≤ f.off C)
    (z : I) (hz : z ≠ t) (pair : 2 ≤ C z) :
    Produces H C (pile t (C t+f.quota C) + pile z 2) := by
  let D := C - pile z 2
  have eq : D + pile z 2 = C := by
    ext l
    simp only [D,Pi.sub_apply,Pi.add_apply,pile]
    by_cases h : l = z
    · subst l; simp; omega
    simp [h]
  have lim : 4*f.quota C < f.off D := by
    have h := f.off_add D (pile z 2)
    rw [eq,f.delta z hz] at h
    omega
  have deliver := f.route D (Or.inr lim)
  rw [show D t = C t by simp [D,pile,hz.symm]] at deliver
  have both := deliver.add (Produces.of_le (le_refl (pile z 2)))
  rwa [eq] at both
end Frame
end Pebbling.Row
#print axioms Pebbling.Row.Frame.donor
