import ScaledFee

namespace Pebbling.Row.Frame
open Finset SimpleGraph
variable {V I : Type*} [DecidableEq V] [DecidableEq I] {G : SimpleGraph V}
    {H : SimpleGraph I} {t : I} (f : Frame H t)

def price (C : Config I) := scaled (C f.a) (C f.i) (C f.j) (C f.b)

omit [DecidableEq I] in
theorem price_le (C : Config I) : 3*f.tax C ≤ f.price C :=
  scaled_floor _ _ _ _

theorem even_donate (C : Config I) {x y : V} (edge : G.Adj x y)
    (full : f.off C = 4*f.quota C+4) (zero : f.price C = 0) :
    ∃ (k : ℕ) (R : Config I),
      Produces (H □ G) (layer x C) (pile (t,x) k + layer y R) ∧
      3*f.weight C ≤ 12*k+9+f.price C+3*f.weight R ∧
      ∀ D, 3*f.weight C+f.price (D+R) ≤ 12*k+9+f.price C+3*f.weight R+f.price D := by
  obtain ⟨ha,hb,hi,hj⟩ := scaled_zero _ _ _ _ _ full zero
  unfold off at full
  by_cases enough : f.quota C+1 ≤ C f.i/4+C f.j/4
  · have h : Produces H C (pile t (C t+f.quota C+1)) := by
      apply route_bound f.ia f.atgt f.ij f.jb f.bt f.it f.ib f.aj f.ab f.jt f.cover
      unfold optimum straight arm
      omega
    have hit := h.layer G x
    rw [layer_pile] at hit
    have empty : layer y (0 : Config I) = 0 := by ext z; simp [layer]
    refine ⟨_,0,by rw [empty,add_zero]; exact hit,?_,?_⟩
    · unfold weight off; omega
    intro D
    rw [add_zero]
    unfold weight off
    omega
  have ai : 2 ≤ C f.i := by omega
  have aj : 2 ≤ C f.j := by omega
  let P := pile f.i 2 + pile f.j 2
  let R := pile f.i 1 + pile f.j 1
  let D := C - P
  have eq : D+P = C := by
    ext z
    apply Nat.sub_add_cancel
    by_cases e : z = f.i
    · simp [P,pile,e,f.ij.ne,ai]
    by_cases g : z = f.j <;> simp [P,pile,e,g,f.ij.ne.symm,aj]
  have pay : Produces H D (pile t (C t+f.quota C)) := by
    apply route_bound f.ia f.atgt f.ij f.jb f.bt f.it f.ib f.aj f.ab f.jt f.cover
    simp [D,P,pile,f.it.symm,f.jt.symm,f.ia.ne.symm,f.aj,f.ib.symm,
      f.jb.ne.symm,f.ij.ne,f.ij.ne.symm,ha,hb]
    unfold optimum straight arm
    omega
  have send (z : I) : Produces (H □ G) (layer x (pile z 2)) (layer y (pile z 1)) := by
    rw [layer_pile,layer_pile]
    exact Produces.move (boxProd_adj_right.mpr edge)
  have move := (send f.i).add (send f.j)
  rw [← layer_add,← layer_add] at move
  change Produces (H □ G) (layer x P) (layer y R) at move
  have hit := (pay.layer G x).add move
  rw [← layer_add,eq,layer_pile] at hit
  have wr : 2 ≤ f.weight R := by
    unfold weight R
    rw [f.off_add,f.delta f.i f.it,f.delta f.j f.jt]
    omega
  refine ⟨_,_,hit,?_,?_⟩
  · change 3*(f.off C+4*C t) ≤ _
    unfold off
    omega
  intro E
  have same : f.price (E+R) ≤ f.price E+1 := by
    unfold price
    have a : (E+R) f.a = E f.a := by simp [R,pile,f.ia.ne.symm,f.aj]
    have b : (E+R) f.b = E f.b := by simp [R,pile,f.ib.symm,f.jb.ne.symm]
    rw [a,b]
    exact scaled_change _ _ _ _ _ _
  change 3*(f.off C+4*C t)+_ ≤ _
  unfold off
  omega

end Pebbling.Row.Frame
#print axioms Pebbling.Row.Frame.even_donate
