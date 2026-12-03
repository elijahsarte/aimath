module

public import Hadamard.Bounds.TemplateBridge
@[expose] public section

namespace Hadamard
open scoped BigOperators

-- Reordering both row and column indices carries the Gram matrix along the
-- same row permutation; it does not change the determinant.
theorem gram_reindex23 (A : ZMatrix 23) (e : Fin 23 ≃ Fin 23) :
    gram (A.submatrix e e) = (gram A).submatrix e e := by
  ext i j
  change (∑ k : Fin 23, A (e i) (e k) * A (e j) (e k)) =
    ∑ k : Fin 23, A (e i) k * A (e j) k
  exact Equiv.sum_comp e (fun k => A (e i) k * A (e j) k)

-- Every concrete canonical-template exclusion also excludes all simultaneous
-- row/column relabelings of its Gram matrix.
theorem template_exclusion_reindex (G : ZMatrix 23)
    (hG : ∀ A : ZMatrix 23, IsSign A → A.det ≠ 0 → gram A = G → False)
    (A : ZMatrix 23) (hA : IsSign A) (hd : A.det ≠ 0)
    (e : Fin 23 ≃ Fin 23) (he : (gram A).submatrix e e = G) : False := by
  let B : ZMatrix 23 := A.submatrix e e
  have hb : IsSign B := fun i j => hA (e i) (e j)
  have hdet : B.det = A.det := Matrix.det_submatrix_equiv_self e A
  have hgram : gram B = G := (gram_reindex23 A e).trans he
  exact hG B hb (by rw [hdet]; exact hd) hgram

end Hadamard
