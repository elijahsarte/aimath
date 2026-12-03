module

public import Hadamard.Bounds.BlockModel
public import Hadamard.Bounds.TemplateRelabel
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
@[expose] public section

namespace Hadamard
open scoped BigOperators

def labelCount23 {b : ℕ} (label : Fin 23 → Fin b) (k : Fin b) : ℕ :=
  (Finset.univ.filter (fun i => label i = k)).card

def pureGram23 {b : ℕ} (label : Fin 23 → Fin b) : ZMatrix 23 := Matrix.of fun i j =>
  if i = j then 23 else if label i = label j then 3 else -1

def incidence23 {b : ℕ} (label : Fin 23 → Fin b) : Matrix (Fin 23) (Fin b) ℚ :=
  Matrix.of fun i k => if label i = k then 1 else 0

def reduced23 {b : ℕ} (label : Fin 23 → Fin b) : Matrix (Fin b) (Fin 23) ℚ :=
  Matrix.of fun k i => ((if k = label i then 4 else 0)-1)/20

theorem pureGram23_factor {b : ℕ} (label : Fin 23 → Fin b) :
    (pureGram23 label).map (fun x : ℤ => (x : ℚ)) =
      (20 : ℚ) • (1 + incidence23 label * reduced23 label) := by
  ext i j
  have h : (incidence23 label * reduced23 label) i j = reduced23 label (label i) j := by
    rw [Matrix.mul_apply]
    simp only [incidence23, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    simp [eq_comm]
  rw [Matrix.smul_apply, Matrix.add_apply, h]
  by_cases hij : i = j
  · subst j
    norm_num [pureGram23, reduced23, Matrix.one_apply]
  · by_cases he : label i = label j
    · norm_num [pureGram23, reduced23, hij, he, Matrix.one_apply]
    · norm_num [pureGram23, reduced23, hij, he, Matrix.one_apply]

theorem reduced23_product {b : ℕ} (label : Fin 23 → Fin b) (k l : Fin b) :
    (reduced23 label * incidence23 label) k l =
      ((if k = l then 4 else 0)-1)/20 * (labelCount23 label l : ℚ) := by
  rw [Matrix.mul_apply]
  calc
    (∑ i : Fin 23, reduced23 label k i * incidence23 label i l) = ∑ i : Fin 23, (if label i = l then ((if k = l then (4 : ℚ) else 0)-1)/20 else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : label i = l
      · simp only [reduced23, incidence23, Matrix.of_apply, h, ite_true, mul_one]
      · simp only [incidence23, Matrix.of_apply, h, ite_false, mul_zero]
    _ = _ := by
      rw [← Finset.sum_filter]
      simp [labelCount23, mul_comm]

-- The reduced determinant is diagonal minus a rank-one matrix. No ordering
-- or realizability assumption is required for this exact formula.
set_option maxHeartbeats 2000000 in
theorem pureGram23_det_formula {b : ℕ} (label : Fin 23 → Fin b) (hb : b ≤ 23) :
    ((pureGram23 label).det : ℚ) = blockModel 23 (List.ofFn (labelCount23 label)) := by
  let d : Fin b → ℚ := fun k => 20+4*(labelCount23 label k : ℚ)
  let U : Matrix (Fin b) (Fin 1) ℚ := Matrix.of fun k _ => 1/d k
  let V : Matrix (Fin 1) (Fin b) ℚ := Matrix.of fun _ k => -(labelCount23 label k : ℚ)
  have hd (k : Fin b) : d k ≠ 0 := by
    dsimp [d]
    positivity
  have hsmall : (20 : ℚ) • (1 + reduced23 label * incidence23 label) =
      Matrix.diagonal d * (1 + U*V) := by
    ext k l
    rw [Matrix.smul_apply, Matrix.add_apply, reduced23_product, Matrix.diagonal_mul,
      Matrix.add_apply, Matrix.mul_apply]
    simp only [Fin.sum_univ_one, U, V, Matrix.of_apply, smul_eq_mul]
    have hc : d k * (1 / d k * -(labelCount23 label l : ℚ)) = -(labelCount23 label l : ℚ) := by
      rw [← mul_assoc, show d k * (1 / d k) = 1 by field_simp [hd k], one_mul]
    by_cases h : k=l
    · subst l
      simp only [Matrix.one_apply, ite_true, mul_add, hc]
      dsimp [d]
      ring
    · simp only [Matrix.one_apply, h, ite_false, mul_add, hc]
      ring
  have hrank : (1 + V*U : Matrix (Fin 1) (Fin 1) ℚ).det =
      1 - ∑ k : Fin b, (labelCount23 label k : ℚ)/d k := by
    rw [Matrix.det_unique, Matrix.add_apply, Matrix.mul_apply]
    simp only [Matrix.one_apply, ite_true, V, U, Matrix.of_apply]
    have hsum : (∑ k : Fin b, -(labelCount23 label k : ℚ) * (1/d k)) =
        -(∑ k : Fin b, (labelCount23 label k : ℚ)/d k) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [hsum, sub_eq_add_neg]
  have hmain : ((pureGram23 label).det : ℚ) =
      (20 : ℚ)^23 * (1 + reduced23 label * incidence23 label).det := by
    rw [Int.cast_det, pureGram23_factor, Matrix.det_smul, Fintype.card_fin, Matrix.det_one_add_mul_comm (incidence23 label) (reduced23 label)]
  have hred := congrArg Matrix.det hsmall
  rw [Matrix.det_smul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_one_add_mul_comm U V, hrank] at hred
  have hred' : (20 : ℚ)^b * (1 + reduced23 label * incidence23 label).det =
      (∏ k : Fin b, d k) * (1 - ∑ k : Fin b, (labelCount23 label k : ℚ)/d k) := by
    simpa only [Fintype.card_fin] using hred
  have hp : (20 : ℚ)^23 = 20^(23-b)*20^b := by
    rw [← pow_add, Nat.sub_add_cancel hb]
  rw [hmain, hp, mul_assoc, hred']
  -- The elaborated coercion List Nat → List Rat is a monadic lift.
  -- Establish its map form before applying the finite tuple identities.
  have hcast (xs : List ℕ) : ((do let a ← xs; pure (a : ℚ)) : List ℚ) = xs.map (fun a : ℕ => (a : ℚ)) := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      change (a : ℚ) :: ((do let z ← xs; pure (z : ℚ)) : List ℚ) = (a : ℚ) :: xs.map (fun a : ℕ => (a : ℚ))
      rw [ih]
  unfold blockModel
  change _ = ((23 : ℚ)-3)^(23-(List.ofFn (labelCount23 label)).length) *
    (List.map (fun k : ℚ => (23 : ℚ)-3+4*k) ((do let a ← List.ofFn (labelCount23 label); pure (a : ℚ)) : List ℚ)).prod *
    (1-(List.map (fun k : ℚ => k/((23 : ℚ)-3+4*k)) ((do let a ← List.ofFn (labelCount23 label); pure (a : ℚ)) : List ℚ)).sum)
  simp only [hcast, List.length_ofFn, List.map_ofFn, Fin.prod_ofFn, Fin.sum_ofFn]
  norm_num [Function.comp_def, d, mul_assoc]

-- Match fibers of equal size, not just a fixed ordering of the rows.
theorem labelCount23_reindex {b : ℕ} (f g : Fin 23 → Fin b)
    (hc : ∀ k, labelCount23 f k = labelCount23 g k) :
    ∃ e : Fin 23 ≃ Fin 23, ∀ i, g (e i) = f i := by
  let E (k : Fin b) : {i : Fin 23 // f i = k} ≃ {i : Fin 23 // g i = k} :=
    Fintype.equivOfCardEq (by simpa only [Fintype.card_subtype, labelCount23] using hc k)
  exact ⟨Equiv.ofFiberEquiv E, Equiv.ofFiberEquiv_map E⟩

theorem pureGram23_reindex {b : ℕ} (f g : Fin 23 → Fin b)
    (hc : ∀ k, labelCount23 f k = labelCount23 g k) :
    ∃ e : Fin 23 ≃ Fin 23, (pureGram23 g).submatrix e e = pureGram23 f := by
  obtain ⟨e, he⟩ := labelCount23_reindex f g hc
  refine ⟨e, ?_⟩
  ext i j
  change (pureGram23 g) (e i) (e j) = (pureGram23 f) i j
  have hij : (e i = e j) ↔ i = j := e.injective.eq_iff
  simp only [pureGram23, Matrix.of_apply, he, hij]

end Hadamard
