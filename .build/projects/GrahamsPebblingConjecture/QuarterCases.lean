import QuarterFee

namespace Pebbling.Row.Frame
open Finset SimpleGraph
variable {I : Type*} [DecidableEq I] {H : SimpleGraph I} {t : I} (f : Frame H t)

def units (C : Config I) := quarter (C f.a) (C f.i) (C f.j) (C f.b)

omit [DecidableEq I] in
theorem exceeds (D : Config I) (large : 16*f.quota D+12+f.units D < 4*f.off D) :
    4*f.quota D+4 = f.off D ∧
      (2 ≤ D f.a ∨ 2 ≤ D f.b ∨ 2 ≤ D f.i ∨ 2 ≤ D f.j) := by
  have b := f.bounds D
  refine ⟨by omega,?_⟩
  by_contra! thin
  unfold off at *
  have all : D f.a = 1 ∧ D f.i = 1 ∧ D f.j = 1 ∧ D f.b = 1 := by omega
  have u : f.units D = 4 := by simp [units,quarter,all.1,all.2.1,all.2.2.1,all.2.2.2]
  omega

theorem corner (C D : Config I) (c : 4*f.quota C+3 = f.off C)
    (ca : C f.a = 1) (cb : C f.b = 1) (ci : C f.i < 2) (cj : C f.j < 2)
    (large : 16*f.quota D+12+f.units D < 4*f.off D)
    (sum : 16*(f.quota C+f.quota D)+24+f.units C+f.units D < 4*(f.off C+f.off D)) :
    f.Boost D C ∨ Produces H D (pile t (D t+f.quota D+1)) := by
  have full := (f.exceeds D large).1
  have one : C f.i+C f.j = 1 ∧ f.quota C = 0 := by unfold off at c; omega
  have unit : f.units C = 3 := by
    unfold units quarter
    split_ifs <;> omega
  have zero : f.units D = 0 := by omega
  obtain ⟨ha,hb,hi,hj⟩ := quarter_zero _ _ _ _ _ full.symm zero
  unfold off at full
  by_cases e : D f.i = 0 ∨ D f.j = 0
  · right
    apply route_bound f.ia f.atgt f.ij f.jb f.bt f.it f.ib f.aj f.ab f.jt f.cover
    unfold optimum straight arm
    omega
  left
  have both : 2 ≤ D f.i ∧ 2 ≤ D f.j := by omega
  change 4*f.quota D+4 = f.off D at full
  by_cases e : C f.i = 1
  · refine ⟨f.i,f.it,both.1,by omega,?_⟩
    apply route_bound f.ia f.atgt f.ij f.jb f.bt f.it f.ib f.aj f.ab f.jt f.cover
    simp [pile,ca,cb,e,show C f.j = 0 by omega,one.2,f.it.symm,f.ia.ne.symm,
      f.ij.ne.symm,f.ib.symm,optimum,straight,across,arm]
  refine ⟨f.j,f.jt,both.2,by omega,?_⟩
  apply route_bound f.ia f.atgt f.ij f.jb f.bt f.it f.ib f.aj f.ab f.jt f.cover
  simp [pile,ca,cb,show C f.j = 1 by omega,show C f.i = 0 by omega,one.2,f.jt.symm,
    f.aj,f.ij.ne,f.jb.ne.symm,optimum,straight,across,arm]

end Pebbling.Row.Frame
