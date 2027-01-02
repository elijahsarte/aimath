import Pebbling
import Mathlib.Combinatorics.SimpleGraph.Metric

/- Weighted layer projection. OpenAI Codex. -/
namespace Pebbling
open SimpleGraph Finset
variable {V I : Type*} [DecidableEq V] [DecidableEq I] [Fintype I]
  {G : SimpleGraph V} {H : SimpleGraph I}

def foldWeight (w : I → ℕ) (C : Config (V × I)) : Config V :=
  fun x => ∑ i, w i * C (x, i)

omit [DecidableEq V] [DecidableEq I] in
private theorem fold_add (w : I → ℕ) (A B : Config (V × I)) :
    foldWeight w (A+B) = foldWeight w A + foldWeight w B := by
  funext x
  simp [foldWeight, Nat.mul_add, sum_add_distrib]

private theorem fold_pile (w : I → ℕ) (x : V) (i : I) (k : ℕ) :
    foldWeight w (pile (x,i) k) = pile x (w i * k) := by
  funext y
  by_cases e : y = x <;> simp [foldWeight, pile, e]

theorem Produces.foldWeight_bound (w : I → ℕ)
    (hw : ∀ ⦃i j⦄, H.Adj i j → w j ≤ 2 * w i)
    {C D : Config (V × I)} (h : Produces (G □ H) C D) :
    Produces G (foldWeight w C) (foldWeight w D) := by
  obtain ⟨R, hr⟩ := h
  have aux : ∀ {B}, Moves (G □ H) C B → Produces G (foldWeight w C) (foldWeight w B) := by
    intro B hb
    induction hb with
    | refl => exact Produces.of_le le_rfl
    | tail _ step ih =>
      apply ih.trans
      cases step with
      | @move A v u adj =>
        obtain ⟨x,i⟩ := v
        obtain ⟨y,j⟩ := u
        rw [fold_add, fold_add, fold_pile, fold_pile, Nat.mul_one, Nat.mul_comm (w i)]
        apply (Produces.of_le le_rfl).add
        change G.Adj x y ∧ i = j ∨ H.Adj i j ∧ x = y at adj
        rcases adj with ⟨e,rfl⟩ | ⟨e,rfl⟩
        · exact Produces.pairs e _
        · apply Produces.of_le
          intro z
          by_cases hz : z = x <;> simp [pile, hz, hw e]
  apply (aux hr).trans
  rw [fold_add]
  exact Produces.of_le (fun x => Nat.le_add_right _ _)

omit [DecidableEq V] in
private theorem fold_layer (w : I → ℕ) (i : I) (C : Config V) :
    foldWeight w (layer i C) = fun x => w i * C x := by
  funext x
  simp [foldWeight, layer]

omit [Fintype I] in
private theorem transfer_path {i j : I} (p : H.Walk i j) (r : V) (k : ℕ) :
    Produces (G □ H) (pile (r,i) (2^p.length * k)) (pile (r,j) k) := by
  induction p with
  | @nil a => simpa using (Produces.of_le (G := G □ H) (le_refl (pile (r,a) k)))
  | cons e p ih =>
    rw [Walk.length_cons, pow_succ', Nat.mul_assoc]
    exact (Produces.pairs (boxProd_adj_right.mpr e) _).trans ih

theorem singleLayer_iff {i j : I} (p : H.Walk i j) (w : I → ℕ)
    (hw : ∀ ⦃a b⦄, H.Adj a b → w b ≤ 2 * w a)
    (hi : w i = 1) (hj : w j = 2^p.length) (C : Config V) (r : V) (k : ℕ) :
    Produces (G □ H) (layer i C) (pile (r,j) k) ↔
    Produces G C (pile r (2^p.length * k)) := by
  constructor
  · intro h
    simpa [fold_layer, fold_pile, hi, hj] using h.foldWeight_bound w hw
  · intro h
    have hl := h.layer H i
    rw [layer_pile] at hl
    exact hl.trans (transfer_path p r k)

/-- For an arbitrary connected second factor the distance cost is exact
when the entire supply is in one layer. -/
theorem singleLayer_distance_iff (hc : H.Connected) (i j : I)
    (C : Config V) (r : V) (k : ℕ) :
    Produces (G □ H) (layer i C) (pile (r,j) k) ↔
    Produces G C (pile r (2^H.dist i j * k)) := by
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist i j
  rw [← hp]
  apply singleLayer_iff p (fun a => 2 ^ H.dist i a)
  · intro a b e
    have h : H.dist i b ≤ H.dist i a + H.dist a b := hc.dist_triangle
    rw [dist_eq_one_iff_adj.mpr e] at h
    simpa only [pow_succ'] using Nat.pow_le_pow_right (by decide : 0 < 2) h
  · simp
  · rw [hp]

#print axioms singleLayer_distance_iff

/-- Joint demands on any number of layers have exactly the folded cost. -/
theorem singleLayer_demands_iff [Fintype V] (hc : H.Connected) (i : I)
    (C : Config V) (D : Config (V × I)) :
    Produces (G □ H) (layer i C) D ↔
    Produces G C (foldWeight (fun a => 2 ^ H.dist i a) D) := by
  let w := fun a => 2 ^ H.dist i a
  constructor
  · intro h
    have hw : ∀ ⦃a b⦄, H.Adj a b → w b ≤ 2 * w a := by
      intro a b e
      have hdist : H.dist i b ≤ H.dist i a + H.dist a b := hc.dist_triangle
      rw [dist_eq_one_iff_adj.mpr e] at hdist
      simpa only [w, pow_succ'] using Nat.pow_le_pow_right (by decide : 0 < 2) hdist
    simpa [w, fold_layer] using h.foldWeight_bound w hw
  · intro h
    apply (h.layer H i).trans
    let src := fun (r : V) (j : I) => pile (r,i) (w j * D (r,j))
    let dst := fun (r : V) (j : I) => pile (r,j) (D (r,j))
    have hs : (∑ r, ∑ j, src r j) = layer i (foldWeight w D) := by
      funext z
      obtain ⟨x,a⟩ := z
      by_cases e : a = i <;> simp [src, pile, layer, foldWeight, e]
    have hd : (∑ r, ∑ j, dst r j) = D := by
      funext z
      obtain ⟨x,a⟩ := z
      simp [dst, pile, ite_and]
    have joint : Produces (G □ H) (∑ r, ∑ j, src r j) (∑ r, ∑ j, dst r j) := by
      apply Produces.sum
      intro r _
      apply Produces.sum
      intro j _
      obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist i j
      simpa [src,dst,w,hp] using transfer_path (G := G) p r (D (r,j))
    rw [hs, hd] at joint
    exact joint

#print axioms singleLayer_demands_iff
end Pebbling
