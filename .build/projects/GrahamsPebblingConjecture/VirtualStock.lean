import VirtualMove

namespace Pebbling.Pentagon
open Finset SimpleGraph
variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V} {t : I} {p goal d : ℕ}

theorem redeem (f : Row.Frame G r) (D : Config (V × I))
    (win : Solvable H (fun i => quota (amount D i)) t) :
    Solvable (G □ H) D (r,t) := by
  refine independent_fiber_packet_delivery D (fun i => quota (amount D i)) 1 ?_ win
  intro i
  by_cases h : quota (amount D i) = 0
  · apply Produces.of_le
    intro z
    simp [pile,h]
  apply Row.ordinary_demand f.ia f.atgt f.ij f.jb f.bt f.it f.ib f.aj f.ab f.jt f.cover
  change 4*quota (amount D i) < amount D i
  unfold quota at h ⊢
  omega

theorem simulate (f : Row.Frame G r) (C : Config (V × I)) {i : I}
    (tall : 2 ≤ quota (amount C i))
    (residue : ∀ j, 4*quota (amount C j)+3 ≤ amount C j)
    (win : Solvable H ((fun z => quota (amount C z))+pile i 1) t) :
    Solvable (G □ H) C (r,t) := by
  let Q : Config I := fun z => quota (amount C z)
  let R := Q - pile i 1
  have eq : Q = R + pile i 1 := by
    ext z
    by_cases e : z = i
    · subst z
      simp [R,Q,pile]
      omega
    simp [R,e,pile]
  change Solvable H (Q+pile i 1) t at win
  rw [eq,add_assoc,RootTree.join_pile] at win
  obtain ⟨j,h,go⟩ := virtual_move R win
  rcases h with e|edge
  · subst j
    rw [← eq] at go
    exact redeem f C go
  have big := residue i
  obtain ⟨A,one,m⟩ := send f C edge (by omega)
  have hi := m i
  simp [pile,edge.ne] at hi
  obtain ⟨D,two,n⟩ := send f A edge (by omega)
  refine (one.trans two).trans (redeem f D ((Produces.of_le ?_).trans go))
  intro z
  have a := m z
  have b := n z
  have res := residue z
  have e := congrFun eq z
  change (R+pile j 1) z ≤ quota (amount D z)
  simp only [Pi.add_apply,Q] at e ⊢
  by_cases zi : z = i
  · subst z
    simp [pile,edge.ne] at e b ⊢
    unfold quota at e ⊢
    omega
  by_cases zj : z = j
  · subst z
    simp [pile,edge.ne.symm] at a b e ⊢
    unfold quota at res e ⊢
    omega
  simp [pile,zi,zj] at a b e ⊢
  rw [b,a,e]

end Pebbling.Pentagon
#print axioms Pebbling.Pentagon.simulate
