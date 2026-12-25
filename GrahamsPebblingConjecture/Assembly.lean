import Pebbling

/-! Exact binary decomposition of arbitrary single-target solutions.
Two subtrees may use the same vertex but must pay for their leaves separately. -/
namespace Pebbling
open SimpleGraph

variable {V : Type*} [DecidableEq V]

inductive Assembly (G : SimpleGraph V) : V → Config V → Prop
  | leaf (v : V) : Assembly G v (pile v 1)
  | join {u v : V} {A B : Config V} (edge : G.Adj u v)
      (left : Assembly G u A) (right : Assembly G u B) : Assembly G v (A+B)

variable {G : SimpleGraph V} {u v r : V} {A C : Config V}

theorem Assembly.sound (tree : Assembly G r A) : Solvable G A r := by
  induction tree with
  | leaf => exact Produces.of_le le_rfl
  | @join x y _ _ edge _ _ left right =>
    have pair : pile x 1 + pile x 1 = pile x 2 := by
      ext w
      by_cases h : w = x <;> simp [pile, h]
    have ready := Produces.add left right
    rw [pair] at ready
    exact ready.trans (Produces.move edge)

/-- Expand one chosen leaf into an arbitrary proof tree. -/
theorem Assembly.substitute (tree : Assembly G r A) (used : 0 < A v)
    (sub : Assembly G v C) :
    ∃ D, A = D + pile v 1 ∧ Assembly G r (D+C) := by
  induction tree with
  | leaf x =>
    by_cases h : v = x
    · subst x
      exact ⟨0, by simp, by simpa using sub⟩
    · simp [pile, h] at used
  | @join x y B E edge left right il ir =>
    by_cases hb : 0 < B v
    · obtain ⟨D, eq, t⟩ := il hb
      exact ⟨D+E, by rw [eq, add_right_comm], by
        rw [add_right_comm]; exact .join edge t right⟩
    · simp only [Pi.add_apply] at used
      obtain ⟨D, eq, t⟩ := ir (by omega)
      exact ⟨B+D, by rw [eq, add_assoc], by
        rw [add_assoc]; exact .join edge left t⟩

theorem assembly_iff_solvable : (∃ A, A ≤ C ∧ Assembly G r A) ↔ Solvable G C r := by
  constructor
  · rintro ⟨A, h, t⟩
    exact (Produces.of_le h).trans t.sound
  rintro ⟨R, moves⟩
  have pull {B D : Config V} (s : Step G B D) (h : ∃ A, A ≤ D ∧ Assembly G r A) :
      ∃ A, A ≤ B ∧ Assembly G r A := by
    obtain ⟨X, le, t⟩ := h
    cases s with
    | @move L x y edge =>
      by_cases pos : 0 < X y
      · have pair := Assembly.join edge (Assembly.leaf x) (Assembly.leaf x)
        obtain ⟨F, eq, cert⟩ := t.substitute pos pair
        refine ⟨_, ?_, cert⟩
        intro w
        have enough := le w
        rw [eq] at enough
        simp only [Pi.add_apply] at enough
        have enoughF : F w ≤ L w := by omega
        apply Nat.add_le_add enoughF
        by_cases hw : w = x <;> simp [pile, hw]
      · refine ⟨X, ?_, t⟩
        intro w
        have enough := le w
        by_cases hw : w = y
        · subst w; exact (Nat.eq_zero_of_not_pos pos).le.trans (Nat.zero_le _)
        · simp [pile, hw] at enough
          exact enough.trans (Nat.le_add_right ..)
  have back {B D : Config V} (path : Moves G B D) :
      (∃ A, A ≤ D ∧ Assembly G r A) → ∃ A, A ≤ B ∧ Assembly G r A := by
    induction path with
    | refl => exact id
    | tail _ step ih => exact fun h => ih (pull step h)
  exact back moves ⟨_, fun _ => Nat.le_add_right .., Assembly.leaf r⟩

end Pebbling
