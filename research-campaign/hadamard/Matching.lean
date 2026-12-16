import Std

/-!
Conditional arithmetic and graph deductions for order 23.
The determinant estimates and the exhaustive censuses are separate
Python arguments. These lemmas do not assume their conclusions globally.
-/

namespace HadamardResearch

/-- The cover penalty at z = 28/23 after multiplying by 529.
Here D is the deleted determinant, A is D times the shorter squared
length, P is the clone determinant, and Q is the original determinant. -/
theorem coverElimination (D A P Q : Int)
    (cloneEq : P + 40 * A = 520 * D)
    (penalty : 529 * Q + 11880 * D ≤ 529 * P + 2760 * A) :
    529 * Q ≤ 460 * P + 24000 * D := by
  omega

/-- The worst of the three upper bounds in disjoint_match.py suffices.
The numeric constants are squared determinants including the 2^22 scale. -/
theorem belowRecord (D A P Q : Int)
    (cloneEq : P + 40 * A = 520 * D)
    (penalty : 529 * Q + 11880 * D ≤ 529 * P + 2760 * A)
    (small : 400 * D ≤ 7323904167376900041169960960000)
    (large : P ≤ 7920723436823904256000000000000) :
    Q < 7725327271241711616000000000000 := by
  have bound := coverElimination D A P Q cloneEq penalty
  omega

/-- In the nonempty negative-edge graph, excluding a matching of size
two and a triangle forces a common center. -/
theorem commonCenter {α : Type} (E : α → α → Prop)
    (symm : ∀ x y, E x y → E y x)
    (loopless : ∀ x, ¬ E x x)
    (meet : ∀ a b x y, E a b → E x y → a = x ∨ a = y ∨ b = x ∨ b = y)
    (noTriangle : ∀ a b c, E a b → E b c → E c a → False)
    (nonempty : ∃ a b, E a b) :
    ∃ c, ∀ x y, E x y → x = c ∨ y = c := by
  have other : ∀ a b x y, E a b → E x y → ¬ (x = a ∨ y = a) →
      ∃ z, E b z ∧ z ≠ a := by
    intro a b x y hab hxy miss
    rcases meet a b x y hab hxy with h | h | h | h
    · exact (miss (Or.inl h.symm)).elim
    · exact (miss (Or.inr h.symm)).elim
    · subst x
      exact ⟨y, hxy, fun hy => miss (Or.inr hy)⟩
    · subst y
      exact ⟨x, symm _ _ hxy, fun hx => miss (Or.inl hx)⟩
  obtain ⟨a,b,hab⟩ := nonempty
  by_cases branch : ∃ u, E b u ∧ u ≠ a
  · obtain ⟨u,hbu,hua⟩ := branch
    refine ⟨b, ?_⟩
    intro x y hxy
    apply Classical.byContradiction
    intro miss
    obtain ⟨v,hav,hvb⟩ := other b a x y (symm _ _ hab) hxy miss
    rcases meet b u a v hbu hav with h | h | h | h
    · subst b
      exact loopless a hab
    · exact hvb h.symm
    · exact hua h
    · subst v
      exact noTriangle a b u hab hbu (symm _ _ hav)
  · refine ⟨a, ?_⟩
    intro x y hxy
    exact Classical.byContradiction (fun miss => branch (other a b x y hab hxy miss))

end HadamardResearch

#print axioms HadamardResearch.coverElimination
#print axioms HadamardResearch.belowRecord
#print axioms HadamardResearch.commonCenter
