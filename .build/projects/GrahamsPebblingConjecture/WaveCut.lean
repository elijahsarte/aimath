import WaveEdge
namespace Pebbling
open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {r i : V}
    {A X : Finset V} {P Q : Config V}

structure WaveCut (G : SimpleGraph V) (r : V) (A X : Finset V) (P Q : Config V) : Prop where
  out : r ∉ A ∪ X
  dis : Disjoint A X
  full : ∀ v, v ≠ r → v ∉ A → 0 < P v
  rest : ∀ v, v ≠ r → v ∉ A → v ∉ X → 0 < Q v
  start : ∀ v ∈ X, Produces G P (pile v 2)
  sub : Q ≤ P
  no : ¬ Solvable G P r
  stop : ∀ a ∈ A, ¬ Solvable G Q a

namespace WaveCut
noncomputable section
open Classical

def cost (G : SimpleGraph V) (r : V) (A X : Finset V) (P Q : Config V) (v : V) :=
  if v = r then 8 else if v ∈ A then 4 else if v ∈ X then 2 else
    if Produces G Q (pile v 2) then 1 else if Produces G P (pile v 2) then 2 else 4

def fee (r : V) (A X : Finset V) (v : V) :=
  if v = r then 8 else if v ∈ A then 4 else if v ∈ X then 2 else 0

theorem small (v : V) : fee r A X v ≤ cost G r A X P Q v := by
  unfold fee cost
  split_ifs <;> omega

theorem edge (h : WaveCut G r A X P Q) {u v : V} (e : G.Adj u v) :
    2*cost G r A X P Q v ≤ 2*cost G r A X P Q u + fee r A X v := by
  let w := cost G r A X P Q
  have hi : 2*w v ≤ 8 + fee r A X v := by
    unfold w cost fee
    split_ifs <;> omega
  by_cases large : 4 ≤ w u
  · change 2*w v ≤ 2*w u + _
    omega
  have pu : Produces G P (pile u 2) := by
    by_cases x : u ∈ X
    · exact h.start u x
    by_cases q : Produces G Q (pile u 2)
    · exact (Produces.of_le h.sub).trans q
    by_contra bad
    simp [w,cost,x,q,bad] at large
    split_ifs at large <;> omega
  have vr : v ≠ r := by
    intro eq
    subst v
    exact h.no (pu.trans (Produces.move e))
  by_cases medium : 2 ≤ w u
  · have pv (n : v ∉ A) := wave_edge e (h.full v vr n) pu
    have lim : 2*w v ≤ 4+fee r A X v := by
      by_cases a : v ∈ A
      · simp [w,cost,fee,vr,a]
      simp [w,cost,fee,vr,a,pv a]
      split_ifs <;> omega
    change 2*w v ≤ 2*w u + _
    omega
  have qu : Produces G Q (pile u 2) := by
    by_contra bad
    unfold w cost at medium
    split_ifs at medium <;> omega
  have va : v ∉ A := fun a => h.stop v a (qu.trans (Produces.move e))
  have qv (n : v ∉ X) := wave_edge e (h.rest v vr va n) qu
  by_cases x : v ∈ X
  · simp [fee,cost,vr,va,x]
    split_ifs <;> omega
  simp [fee,cost,vr,va,x,qv x]
  split_ifs <;> omega

end
end WaveCut
end Pebbling
#print axioms Pebbling.WaveCut.edge
