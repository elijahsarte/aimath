import Support

/-! An integer path weight accounts for every floor in forward transfers.
Independent packets can be added to its stock before the transfers begin. -/

namespace Pebbling

open SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

omit [DecidableEq V] in
def walkWeight (C : Config V) {x r : V} (p : G.Walk x r) : ℕ :=
  match p with
  | .nil => C x
  | .cons _ tail => C x + 2 * walkWeight C tail

def walkStock (C : Config V) {x r : V} (p : G.Walk x r) : Config V :=
  fun v => p.support.count v * C v

/-- On a walk with independent stock at each visit, forwarding along the
walk realizes the integer weight test for any target demand. -/
theorem walk_weight_delivers (C : Config V) {x r : V} (p : G.Walk x r)
    (bonus k : ℕ) (enough : 2 ^ p.length * k ≤ bonus + walkWeight C p) :
    Produces G (walkStock C p + pile x bonus) (pile r k) := by
  induction p generalizing bonus with
  | @nil a =>
    simp [walkWeight] at enough
    apply Produces.of_le
    intro w
    by_cases h : w = a
    · subst w
      simp [walkStock, pile]
      omega
    · simp [walkStock, pile, h]
  | @cons a b r edge tail ih =>
    have split : walkStock C (Walk.cons edge tail) = walkStock C tail + pile a (C a) := by
      ext v
      by_cases h : a = v <;> simp [walkStock, pile, h, Ne.symm, Nat.add_mul]
    have atSource : pile a (C a) + pile a bonus = pile a (C a + bonus) := by
      ext v
      by_cases h : v = a <;> simp [pile, h]
    let sent := (C a + bonus) / 2
    have forward : Produces G (pile a (C a + bonus)) (pile b sent) := by
      apply Produces.trans _ (Produces.pairs edge sent)
      apply Produces.of_le
      intro v
      by_cases h : v = a <;> simp [pile, h, sent]
      omega
    have tailBudget : 2 ^ tail.length * k ≤ sent + walkWeight C tail := by
      rw [Walk.length_cons, Nat.pow_succ, mul_assoc,
        mul_left_comm (2 ^ tail.length) 2] at enough
      simp only [walkWeight] at enough
      dsimp [sent]
      omega
    rw [split, add_assoc, atSource]
    exact ((Produces.of_le (le_refl (walkStock C tail))).add forward).trans (ih sent tailBudget)

/-- An ordinary simple path can use the entire initial stock on its vertices.
It needs no assumption about piles elsewhere. -/
theorem path_weight_solves {C : Config V} {x r : V} (p : G.Walk x r)
    (path : p.IsPath) (enough : 2 ^ p.length ≤ walkWeight C p) :
    Solvable G C r := by
  have route := walk_weight_delivers C p 0 1 (by simpa using enough)
  apply Produces.trans _ route
  apply Produces.of_le
  intro v
  have count : p.support.count v ≤ 1 := List.nodup_iff_count_le_one.mp path.support_nodup v
  have mul := Nat.mul_le_mul_right (C v) count
  simpa [walkStock, pile] using mul

end Pebbling
