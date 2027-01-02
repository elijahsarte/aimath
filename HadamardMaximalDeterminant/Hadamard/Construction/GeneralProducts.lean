module

public import Hadamard.Construction.PaleyMonoid
@[expose] public section

namespace Hadamard

-- Induction over an arbitrary list of certified seed orders, not a fixed monoid.
theorem orthogonal_list_product (ns : List ℕ)
    (h : ∀ n ∈ ns, ∃ A : ZMatrix n, orthogonalSigns (Fin n) A) :
    ∃ A : ZMatrix ns.prod, orthogonalSigns (Fin ns.prod) A := by
  induction ns with
  | nil =>
    rw [List.prod_nil]
    exact sylvester_exists 0
  | cons n ns ih =>
    obtain ⟨A,hA⟩ := h n (by simp)
    obtain ⟨B,hB⟩ := ih (fun m hm => h m (by simp [hm]))
    rw [List.prod_cons]
    exact orthogonal_product_exists hA hB

theorem exact_maximum_list_product (ns : List ℕ) (hp : 0 < ns.prod)
    (h : ∀ n ∈ ns, ∃ A : ZMatrix n, orthogonalSigns (Fin n) A) :
    ∃ d : ℕ, MaximumValue ns.prod d ∧ d*d = ns.prod^ns.prod := by
  obtain ⟨A,hA⟩ := orthogonal_list_product ns h
  exact ⟨score A, orthogonal_is_maximum hp hA, orthogonal_score_sq hA⟩

end Hadamard
