import Init

namespace Hadamard.PathColumns

-- When the two leaves agree, flip the column so both are positive.
-- The centre is ±1, the four tail sums total -20 + 2s, and their
-- squared norms total 4 + 8q since each is odd and at most 5 in modulus.
def equation (z s q : Int) : Prop :=
  900 * (108 - 24*z) + (100 + 40*z + 34*s)^2 = 3672*q

set_option maxHeartbeats 2000000 in
theorem agreeing (z s q : Int) (hz : z = -1 ∨ z = 1)
    (hs : -20 ≤ s ∧ s ≤ 20 ∧ s % 2 = 0)
    (hq : 4 ≤ q ∧ q ≤ 100 ∧ q % 8 = 4)
    (he : equation z s q) : 92 ≤ q := by
  have check : ∀ i : Fin 2, ∀ j : Fin 21, ∀ k : Fin 13,
      equation (2*(i.val : Int)-1) (2*(j.val : Int)-20) (8*(k.val : Int)+4) →
      92 ≤ 8*(k.val : Int)+4 := by
    unfold equation
    decide +kernel
  let i : Fin 2 := ⟨((z+1)/2).toNat, by omega⟩
  let j : Fin 21 := ⟨((s+20)/2).toNat, by omega⟩
  let k : Fin 13 := ⟨(q/8).toNat, by omega⟩
  have h := check i j k
  have hi : 2*(i.val : Int)-1 = z := by dsimp [i]; omega
  have hj : 2*(j.val : Int)-20 = s := by dsimp [j]; omega
  have hk : 8*(k.val : Int)+4 = q := by dsimp [k]; omega
  rw [hi, hj, hk] at h
  exact h he

-- Each pair stores the leaf product and the tail sum of squares.
def admissible (p : Int × Int) : Prop :=
  (p.1 = -1 ∧ 0 ≤ p.2) ∨
  (p.1 = 1 ∧ 4 ≤ p.2 ∧ p.2 ≤ 100 ∧ p.2 % 8 = 4 ∧
    ∃ z s, (z = -1 ∨ z = 1) ∧ (-20 ≤ s ∧ s ≤ 20 ∧ s % 2 = 0) ∧ equation z s p.2)

theorem bound (ps : List (Int × Int)) (h : ∀ p ∈ ps, admissible p) :
    46 * ((ps.length : Int) + (ps.map Prod.fst).sum) ≤ (ps.map Prod.snd).sum := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    have tail := ih fun w hw => h w (List.mem_cons_of_mem _ hw)
    simp only [List.length_cons, List.map_cons, List.sum_cons, Int.natCast_add,
      Int.natCast_one]
    rcases h p (by simp) with hp | ⟨hp, lo, hi, rem, z, s, hz, hs, he⟩
    · omega
    · have := agreeing z s p.2 hz hs ⟨lo, hi, rem⟩ he
      omega

theorem impossible (ps : List (Int × Int)) (h : ∀ p ∈ ps, admissible p)
    (n : ps.length = 23) (leaves : (ps.map Prod.fst).sum = -1)
    (tail : (ps.map Prod.snd).sum = 700) : False := by
  have := bound ps h
  omega

end Hadamard.PathColumns
