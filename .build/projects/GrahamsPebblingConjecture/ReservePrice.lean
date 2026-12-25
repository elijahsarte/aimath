import Assembly

/-! A price table gives a lower bound on the number of pebbles
needed at one source, with arbitrary extra stock at all other sites. -/
namespace Pebbling

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

def away (a : V) (C : Config V) : Config V := fun v => if v = a then 0 else C v

/-- The table is indexed by the exact off-source leaf multiset. Only
entries below the available stock need to be checked. -/
theorem reserve_price_lower {a r : V} {C : Config V} (price : Config V → V → ℕ)
    (unit : price 0 a ≤ 1)
    (free : ∀ v, v ≠ a → 0 < C v → price (pile v 1) v = 0)
    (split : ∀ A B : Config V, A+B ≤ away a C →
      ∀ v w, G.Adj v w → price (A+B) w ≤ price A v + price B v)
    (possible : Solvable G C r) :
    ∃ D, D ≤ away a C ∧ price D r ≤ C a := by
  obtain ⟨D, le, tree⟩ := assembly_iff_solvable.mpr possible
  have bound {x : V} {L : Config V} (t : Assembly G x L) (fits : L ≤ C) :
      price (away a L) x ≤ L a := by
    induction t with
    | leaf v =>
      by_cases va : v = a
      · subst v
        have eq : away a (pile a 1) = 0 := by
          ext y
          by_cases e : y = a <;> simp [away, pile, e]
        simpa [eq, pile] using unit
      · have eq : away a (pile v 1) = pile v 1 := by
          ext y
          by_cases e : y = a <;> simp [away, pile, e, Ne.symm va]
        have pos : 1 ≤ C v := by simpa [pile] using fits v
        rw [eq, free v va pos]
        exact Nat.zero_le _
    | @join v w A B edge _ _ left right =>
      have eq : away a (A+B) = away a A + away a B := by
        ext y
        by_cases e : y = a <;> simp [away, e]
      have ok : away a A + away a B ≤ away a C := by
        rw [← eq]
        intro y
        by_cases e : y = a
        · simp [away, e]
        · simpa [away, e] using fits y
      rw [eq]
      apply (split _ _ ok v w edge).trans
      exact Nat.add_le_add (left (fun y => (Nat.le_add_right ..).trans (fits y)))
        (right (fun y => (Nat.le_add_left ..).trans (fits y)))
  refine ⟨away a D, ?_, (bound tree le).trans (le a)⟩
  intro y
  by_cases e : y = a <;> simp [away, e, le y]


/-- A complete alternative for a fixed stock and any chosen source.
Prices only have to distinguish feasible costs from a sentinel one above
the available source stock. -/
theorem solvable_iff_reserve_prices (G : SimpleGraph V) (C : Config V) (a r : V) :
    Solvable G C r ↔
    ∀ price : Config V → V → ℕ, (∀ D v, price D v ≤ C a + 1) →
      price 0 a ≤ 1 →
      (∀ v, v ≠ a → 0 < C v → price (pile v 1) v = 0) →
      (∀ A B : Config V, A+B ≤ away a C →
        ∀ v w, G.Adj v w → price (A+B) w ≤ price A v + price B v) →
      ∃ D, D ≤ away a C ∧ price D r ≤ C a := by
  classical
  constructor
  · intro good price _ unit free split
    exact reserve_price_lower price unit free split good
  intro all
  let ok (D : Config V) (v : V) (k : ℕ) :=
    k = C a + 1 ∨ Assembly G v (D + pile a k)
  have ex (D : Config V) (v : V) : ∃ k, ok D v k := ⟨_, Or.inl rfl⟩
  let cost (D : Config V) (v : V) := Nat.find (ex D v)
  have spec D v : ok D v (cost D v) := Nat.find_spec (ex D v)
  have cap D v : cost D v ≤ C a + 1 := Nat.find_min' (ex D v) (Or.inl rfl)
  have unit : cost 0 a ≤ 1 := by
    apply Nat.find_min' (ex 0 a)
    exact Or.inr (by simpa using (Assembly.leaf (G := G) a))
  have free (v : V) (_ : v ≠ a) (_ : 0 < C v) : cost (pile v 1) v = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply Nat.find_min' (ex (pile v 1) v)
    have empty : pile a 0 = 0 := by ext x; simp [pile]
    exact Or.inr (by rw [empty, add_zero]; exact .leaf v)
  have split (A B : Config V) (_ : A+B ≤ away a C) (v w : V) (edge : G.Adj v w) :
      cost (A+B) w ≤ cost A v + cost B v := by
    rcases spec A v with h | left
    · have := cap (A+B) w
      omega
    rcases spec B v with h | right
    · have := cap (A+B) w
      omega
    apply Nat.find_min' (ex (A+B) w)
    right
    have eq : A+B + pile a (cost A v + cost B v) =
        (A + pile a (cost A v)) + (B + pile a (cost B v)) := by
      ext x
      by_cases e : x = a <;> simp [pile, e]; omega
    rw [eq]
    exact .join edge left right
  obtain ⟨D, le, affordable⟩ := all cost cap unit free split
  rcases spec D r with over | tree
  · omega
  apply assembly_iff_solvable.mp
  refine ⟨_, ?_, tree⟩
  intro v
  have paid := le v
  by_cases e : v = a
  · subst v
    simp [away] at paid
    simpa [pile, paid] using affordable
  · simpa [away, pile, e] using paid

end Pebbling
