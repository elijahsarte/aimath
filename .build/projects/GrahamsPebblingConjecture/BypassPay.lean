import BypassCut
namespace Pebbling
open Finset SimpleGraph Transport
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {r a b x : V} {U B W K L : Config V} {A : Finset V} {k : ℕ}

theorem Transport.Tally.route {g : V → V → ℕ} (t : Tally G K L A k U B W g) :
    Produces G (L+(U+U)) W := by
  apply balance_realize g t.legal
  intro i
  have le : B i ≤ L i := t.use i
  rw [t.arrive,t.depart]
  simp only [Pi.add_apply]
  omega

theorem last_four (ab : a ≠ b) (xa : LastTwo G r x a) (xb : LastTwo G r x b)
    (total : (∑ z,W z) = 2) (support : ∀ i, i ∉ ({a,b} : Finset V) → W i = 0) :
    Produces G (W + pile x 4) (pile r 2) := by
  have eq : (∑ z ∈ ({a,b} : Finset V),W z) = 2 := by
    rw [← total]
    exact sum_subset (subset_univ _) fun i _ hi => support i hi
  rw [sum_insert (by simp [ab]),sum_singleton] at eq
  by_cases ha : 2 ≤ W a
  · have sub : pile a 2 ≤ W := by
      intro z
      by_cases e : z = a <;> simp [pile,e,ha]
    have win := ((Produces.of_le sub).trans (Produces.move xa.2.1)).add (wave_four xb)
    rw [RootTree.join_pile] at win
    exact win
  by_cases hb : 2 ≤ W b
  · have sub : pile b 2 ≤ W := by
      intro z
      by_cases e : z = b <;> simp [pile,e,hb]
    have win := ((Produces.of_le sub).trans (Produces.move xb.2.1)).add (wave_four xa)
    rw [RootTree.join_pile] at win
    exact win
  have sub : pile a 1 + pile b 1 ≤ W := by
    intro z
    by_cases e : z = a
    · subst z; simp [pile,ab]; omega
    by_cases g : z = b
    · subst z; simp [pile,ab.symm]; omega
    simp [pile,e,g]
  have hit := (Produces.move xa.1).add (Produces.move xb.1)
  rw [RootTree.join_pile] at hit
  have step := (Produces.of_le sub).add hit
  rw [add_add_add_comm (pile a 1) (pile b 1) (pile a 1) (pile b 1),
    RootTree.join_pile,RootTree.join_pile] at step
  have pay := (Produces.move xa.2.1).add (Produces.move xb.2.1)
  rw [RootTree.join_pile] at pay
  exact step.trans pay

theorem Bypass.impossible (h : Bypass G r x a b K L) : False := by
  classical
  obtain ⟨D,E,F,g,t⟩ := tally h.paths
  let R := K-D
  have eq : D+R = K := by
    ext z
    exact Nat.add_sub_of_le (t.stock z)
  have size := congrArg (fun T : Config V => ∑ z,T z) eq
  simp only [Pi.add_apply,sum_add_distrib,t.single,h.total] at size
  have move := wave_send (U := R) (fun z hz =>
    (h.donors z (hz.trans_le (Nat.sub_le (K z) _))).1)
  rw [show (∑ z,R z) = 3 by omega] at move
  have rest := (Produces.of_le (le_refl (pile x 1))).add move
  rw [RootTree.join_pile] at rest
  have win := (t.route.add rest).trans (last_four h.ab h.xa h.xb t.total t.dest)
  apply h.bad
  refine (Produces.of_le ?_).trans win
  intro z
  have c := congrFun eq z
  simp only [Pi.add_apply] at c ⊢
  omega

end Pebbling
#print axioms Pebbling.Bypass.impossible
