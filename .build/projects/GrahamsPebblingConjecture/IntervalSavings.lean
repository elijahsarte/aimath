import PacketRouting

namespace Pebbling
open SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- A marked site on a walk replaces a full packet from the source. -/
theorem marked_walk_saving {x y r : V} (first : G.Walk x y) (last : G.Walk y r)
    (C : Config V) (ne : y ≠ x) (mark : 0 < C y)
    (budget : 2 ^ (first.length + last.length) ≤ C x + 2 ^ first.length) :
    Solvable G C r := by
  have positive : 0 < 2 ^ last.length := Nat.pow_pos (by decide)
  have cost : 2 ^ first.length * (2 ^ last.length - 1) ≤ C x := by
    rw [Nat.mul_sub,Nat.mul_one,← pow_add]
    omega
  have stock : pile x (2 ^ first.length * (2 ^ last.length - 1)) + pile y 1 ≤ C := by
    intro v
    by_cases h : v = x
    · subst v
      simp [pile,ne.symm,cost]
    by_cases e : v = y
    · subst v
      simp [pile,ne]
      exact mark
    simp [pile,h,e]
  have join : pile y (2 ^ last.length - 1) + pile y 1 = pile y (2 ^ last.length) := by
    ext v
    by_cases h : v = y <;> simp [pile,h,Nat.sub_add_cancel positive]
  have route := (packets_along_walk first (2 ^ last.length - 1)).add
    (Produces.of_le (le_refl (pile y 1)))
  rw [join] at route
  have finish := packets_along_walk last 1
  rw [Nat.mul_one] at finish
  exact ((Produces.of_le stock).trans route).trans finish

/-- Any stock four below the direct walk cost suffices with one marked site
at least two steps from the source on an equally short route. -/
theorem four_short_mark {x y r : V} (first : G.Walk x y) (last : G.Walk y r)
    (C : Config V) (ne : y ≠ x) (mark : 0 < C y) (far : 2 ≤ first.length)
    (budget : 2 ^ (first.length + last.length) ≤ C x + 4) : Solvable G C r := by
  have lower : 4 ≤ 2 ^ first.length := Nat.pow_le_pow_right (by decide : 0 < 2) far
  exact marked_walk_saving first last C ne mark (by omega)

end Pebbling
#print axioms Pebbling.four_short_mark
