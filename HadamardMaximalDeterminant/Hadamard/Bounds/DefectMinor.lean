module

public import Hadamard.Bounds.NonTemplate
public import Hadamard.Bounds.TripleMinor
@[expose] public section

namespace Hadamard

-- The P3 (nontransitive block) minor has a fixed determinant, independent of n.
theorem induced_path_triple_det (n : ℤ) :
    (!![n, 3, -1; 3, n, 3; -1, 3, n] : ZMatrix 3).det = n^3-19*n-18 := by
  rw [tripleModel_det]
  unfold tripleModel
  ring

-- A correlation outside {-1,3} forces a stricter principal-minor bound.
theorem outsideTemplate_triple_bound (a b c : ℤ) (ha : -23 ≤ a) (ha' : a ≤ 23)
    (hm : a % 4 = 3) (h1 : a ≠ -1) (h3 : a ≠ 3) :
    tripleModel 23 a b c ≤ 11592 := by
  have he := outsideTemplate_energy a hm h1 h3
  have ht := tripleModel_pair 23 a b c ha ha'
  linarith only [he, ht]

-- If a near relation fails transitivity, a path with distinct endpoints
-- actually occurs and the third correlation must be -1 in the binary alphabet.
theorem nontransitive_path23 {A : ZMatrix 23}
    (halphabet : ∀ i j, i ≠ j → gram A i j = -1 ∨ gram A i j = 3)
    (i j k : Fin 23) (hij : nearRelation23 A i j) (hjk : nearRelation23 A j k)
    (hik : ¬ nearRelation23 A i k) :
    i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ gram A i j = 3 ∧ gram A j k = 3 ∧ gram A i k = -1 := by
  have h1 : i ≠ j := by
    intro h
    subst j
    exact hik hjk
  have h2 : j ≠ k := by
    intro h
    subst k
    exact hik hij
  have h3 : i ≠ k := fun h => hik (Or.inl h)
  have h4 : gram A i j = 3 := hij.resolve_left h1
  have h5 : gram A j k = 3 := hjk.resolve_left h2
  exact ⟨h1,h2,h3,h4,h5,(halphabet i k h3).resolve_right (fun h => hik (Or.inr h))⟩

end Hadamard
