import Pebbling
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Rooted bounds for a Cartesian product with a clique from horizontal pair transfers
and transport along an occupied copy of the connected factor. -/

namespace Pebbling

open Finset SimpleGraph

variable {V I : Type*} [DecidableEq V] [DecidableEq I]

abbrev withClique (G : SimpleGraph V) (I : Type*) := G □ (⊤ : SimpleGraph I)

theorem full_layer_route {G : SimpleGraph V} {H : SimpleGraph I} (hg : G.Connected)
    (C : Config (V × I)) {x r : V} {i j t : I} (first : i = j ∨ H.Adj i j)
    (last : j = t ∨ H.Adj j t) (pair : 2 ≤ C (x, i)) (full : ∀ v, 1 ≤ C (v, j)) :
    Solvable (G □ H) C (r, t) := by
  let ones : Config V := fun _ => 1
  have start : Produces (G □ H) C (layer j (ones + pile x 1)) := by
    rw [layer_add, layer_pile]
    by_cases hij : i = j
    · subst i
      apply Produces.of_le
      intro ⟨v, l⟩
      by_cases hl : l = j <;> by_cases hv : v = x <;>
        simp_all [layer, ones, pile, Prod.ext_iff]
    · have available : layer j ones + pile (x, i) 2 ≤ C := by
        intro ⟨v, l⟩
        by_cases hl : l = j <;> by_cases hli : l = i <;> by_cases hv : v = x <;>
          simp_all [layer, ones, pile, Prod.ext_iff]
      exact (Produces.of_le available).trans
        ((Produces.of_le (le_refl (layer j ones))).add
          (Produces.move (boxProd_adj_right.mpr (first.resolve_left hij))))
  have route := (occupied_path hg x r).layer H j
  rw [layer_pile] at route
  apply (start.trans route).trans
  by_cases hj : j = t
  · subst t
    apply Produces.of_le
    intro z
    by_cases hz : z = (r, j) <;> simp [pile, hz]
  · exact Produces.move (boxProd_adj_right.mpr (last.resolve_left hj))

theorem full_layer_solves {G : SimpleGraph V} (hg : G.Connected) (C : Config (V × I))
    {x r : V} {i j t : I} (pair : 2 ≤ C (x, i)) (full : ∀ v, 1 ≤ C (v, j)) :
    Solvable (withClique G I) C (r, t) :=
  full_layer_route hg C ((eq_or_ne i j).imp_right (top_adj i j).mpr)
    ((eq_or_ne j t).imp_right (top_adj j t).mpr) pair full

variable [Fintype V] [Fintype I]

/-- Keep the target column and send all disjoint pairs from every other column. -/
def sent (C : Config (V × I)) (t : I) (z : V × I) : ℕ :=
  if z.2 = t then C z else C z / 2

def compressed (C : Config (V × I)) (t : I) : Config V :=
  fun x => ∑ i, sent C t (x, i)

theorem compress_legal (G : SimpleGraph V) (C : Config (V × I)) (t : I) :
    Produces (withClique G I) C (layer t (compressed C t)) := by
  have one (z : V × I) : Produces (withClique G I)
      (pile z (C z)) (pile (z.1, t) (sent C t z)) := by
    obtain ⟨v, i⟩ := z
    by_cases hi : i = t
    · subst i
      simpa [sent] using (Produces.of_le (G := withClique G I) (le_refl (pile (v, t) (C (v, t)))))
    · simp only [sent, hi, ite_false]
      have edge : (withClique G I).Adj (v, i) (v, t) := boxProd_adj_right.mpr ((top_adj i t).mpr hi)
      apply Produces.trans _ (Produces.pairs edge (C (v, i) / 2))
      apply Produces.of_le
      intro w
      by_cases hw : w = (v, i) <;> simp [pile, hw]
      omega
  have assembled := Produces.sum univ _ _ (fun z _ => one z)
  have source : (∑ z, pile z (C z)) = C := by
    ext w
    simp [Finset.sum_apply, pile]
  have dest : (∑ z : V × I, pile (z.1, t) (sent C t z)) = layer t (compressed C t) := by
    ext ⟨v, j⟩
    by_cases hj : j = t
    · subst j
      simp [Finset.sum_apply, Fintype.sum_prod_type, pile, layer, compressed]
      rw [Finset.sum_comm]
      simp
    · simp [Finset.sum_apply, pile, layer, Prod.ext_iff, hj]
  rwa [source, dest] at assembled

theorem at_most_one_with_hole {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → ℕ) (h : ∀ a, f a ≤ 1) {x : α} (hx : f x = 0) :
    ∑ a, f a ≤ Fintype.card α - 1 := by
  have split := Finset.sum_erase_add univ f (mem_univ x)
  have bound := sum_le_sum (s := univ.erase x) (fun a _ => h a)
  rw [← split, hx, add_zero]
  simpa using bound

omit [Fintype V] in
theorem root_present {G : SimpleGraph V} {C : Config V} {r : V}
    (h : 0 < C r) : Solvable G C r := by
  apply Produces.of_le
  intro w
  by_cases hw : w = r
  · simp [pile, hw]
    omega
  · simp [pile, hw]

/-- An unsolvable placement with a pair loses at least one odd remainder from each
non-target column. The target column contributes its full size to compression. -/
theorem clique_obstruction {G : SimpleGraph V} (hg : G.Connected)
    {C : Config (V × I)} {r : V} {t : I} (bad : ¬ Solvable (withClique G I) C (r, t))
    (pair : ∃ z, 2 ≤ C z) :
    (∑ z, C z) + (∑ v, C (v, t)) ≤
      2 * (∑ v, compressed C t v) + (Fintype.card I - 1) * (Fintype.card V - 1) := by
  classical
  obtain ⟨⟨x, i⟩, hx⟩ := pair
  have hole (j : I) : ∃ v, C (v, j) = 0 := by
    by_contra! positive
    exact bad (full_layer_solves hg C hx (fun v => Nat.pos_of_ne_zero (positive v)))
  let rems (j : I) := ∑ v, C (v, j) % 2
  have hr (j : I) : rems j ≤ Fintype.card V - 1 := by
    obtain ⟨v, hv⟩ := hole j
    exact at_most_one_with_hole _ (fun _ => by omega) (x := v) (by simp [hv])
  have per (j : I) : (∑ v, C (v, j)) + (if j = t then ∑ v, C (v, t) else 0) =
      2 * (∑ v, sent C t (v, j)) + (if j = t then 0 else rems j) := by
    by_cases hj : j = t
    · subst j
      simp [sent, two_mul]
    · simp only [hj, ite_false, add_zero, rems, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact sum_congr rfl (fun v _ => by simp [sent, hj]; omega)
  have total := Finset.sum_congr (s₁ := (univ : Finset I)) rfl (fun j _ => per j)
  have remainders : (∑ j, if j = t then 0 else rems j) ≤
      (Fintype.card I - 1) * (Fintype.card V - 1) := by
    have e := Finset.sum_erase_add univ (fun j => if j = t then 0 else rems j) (mem_univ t)
    rw [← e, ite_eq_left rfl, add_zero]
    simpa [card_erase_of_mem] using
      (sum_le_sum (s := univ.erase t) (g := fun _ => Fintype.card V - 1)
        (fun j hj => by rw [ite_eq_right (mem_erase.mp hj).1]; exact hr j))
  simp only [sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', mem_univ, ite_true] at total
  rw [Fintype.sum_prod_type, Finset.sum_comm, total]
  unfold compressed
  rw [Finset.sum_comm (f := fun v j => sent C t (v, j))]
  exact Nat.add_le_add_left remainders _

/-- A rooted bound only assumes a sufficient size for the specified root in the factor. -/
theorem clique_root_bound {G : SimpleGraph V} (hg : G.Connected) (p : ℕ) (r : V)
    (base : ∀ D : Config V, p ≤ ∑ v, D v → Solvable G D r)
    (C : Config (V × I)) (t : I)
    (size : max (Fintype.card V * Fintype.card I)
        ((Fintype.card I - 1) * (Fintype.card V - 1) + 2 * p - 1) ≤ ∑ z, C z) :
    Solvable (withClique G I) C (r, t) := by
  by_contra bad
  have emptyRoot : C (r, t) = 0 := by
    by_contra! h
    exact bad (root_present (Nat.pos_of_ne_zero h))
  by_cases hasPair : ∃ z, 2 ≤ C z
  · have small : (∑ v, compressed C t v) < p := by
      by_contra! large
      have onLayer := (base (compressed C t) large).layer (⊤ : SimpleGraph I) t
      rw [layer_pile] at onLayer
      exact bad ((compress_legal G C t).trans onLayer)
    have obstruction := clique_obstruction hg bad hasPair
    have lower := (le_max_right _ _).trans size
    omega
  · push Not at hasPair
    have small := at_most_one_with_hole C (fun z => by have := hasPair z; omega) emptyRoot
    rw [Fintype.card_prod] at small
    have lower := (le_max_left _ _).trans size
    have hcard : 0 < Fintype.card (V × I) := Fintype.card_pos_iff.mpr ⟨(r, t)⟩
    rw [Fintype.card_prod] at hcard
    omega

omit [Fintype V] in
private theorem step_needs_pair {G : SimpleGraph V} {C D : Config V} (h : Step G C D) :
    ∃ x, 2 ≤ C x := by
  cases h with
  | @move R v w edge =>
    exact ⟨v, by simp [pile]⟩

/-- A singleton at every vertex except the root gives the rooted order lower bound. -/
theorem order_le_rooted_sufficient {G : SimpleGraph V} {p : ℕ} (r : V)
    (h : ∀ C : Config V, p ≤ ∑ v, C v → Solvable G C r) : Fintype.card V ≤ p := by
  classical
  let C : Config V := fun v => if v = r then 0 else 1
  have count : ∑ v, C v = Fintype.card V - 1 := by
    rw [← sum_erase_add univ C (mem_univ r)]
    have ones : (∑ v ∈ univ.erase r, C v) = ∑ _ ∈ univ.erase r, 1 := by
      exact sum_congr rfl (fun _ hv => ite_eq_right (mem_erase.mp hv).1)
    simp [ones, C]
  by_contra! less
  obtain ⟨R, walk⟩ := h C (by omega)
  rcases walk.cases_head with eq | ⟨D, step, _⟩
  · have e := congrFun eq r
    simp [C, pile] at e
    omega
  · obtain ⟨v, hv⟩ := step_needs_pair step
    by_cases he : v = r <;> simp [C, he] at hv

theorem order_le_sufficient [Nonempty V] {G : SimpleGraph V} {p : ℕ}
    (h : Sufficient G p) : Fintype.card V ≤ p :=
  order_le_rooted_sufficient (Classical.choice inferInstance) (fun C hC => h C hC _)

private theorem rectangle_identity {n g : ℕ} (hn : 0 < n) (hg : 0 < g) :
    (n - 1) * (g - 1) + n + g = g * n + 1 := by
  cases n with
  | zero => omega
  | succ n =>
    cases g with
    | zero => omega
    | succ g => simp [Nat.succ_mul, Nat.mul_succ, Nat.mul_comm]; omega

theorem clique_sufficient {G : SimpleGraph V} (hg : G.Connected) (p : ℕ)
    (base : Sufficient G p) :
    Sufficient (withClique G I) (max (Fintype.card V * Fintype.card I)
      ((Fintype.card I - 1) * (Fintype.card V - 1) + 2 * p - 1)) := by
  intro C size ⟨r, t⟩
  exact clique_root_bound hg p r (fun D h => base D h r) C t size

/-- The order is the exact pebbling number once the clique order is at least
twice the base bound minus the base order. -/
theorem large_clique_exact [Nonempty I] {G : SimpleGraph V} (hg : G.Connected)
    (p : ℕ) (base : Sufficient G p) (large : 2 * p ≤ Fintype.card I + Fintype.card V) :
    HasPebblingNumber (withClique G I) (Fintype.card V * Fintype.card I) := by
  have : Nonempty V := hg.nonempty
  have id := rectangle_identity (n := Fintype.card I) (g := Fintype.card V)
    Fintype.card_pos Fintype.card_pos
  refine ⟨?_, ?_⟩
  · intro C h r
    apply clique_sufficient hg p base C _ r
    exact max_le h (by omega)
  · intro k hk
    simpa only [Fintype.card_prod] using order_le_sufficient hk

/-- Write the excess of the base pebbling bound over its order as d.
The criterion includes Class 0 base graphs (d = 0). -/
theorem graham_clique_of_excess [Nonempty I] {G : SimpleGraph V} (hg : G.Connected)
    (d : ℕ) (base : Sufficient G (Fintype.card V + d))
    (large : Fintype.card V + 2 * d ≤ Fintype.card I * (d + 1)) :
    Sufficient (withClique G I) ((Fintype.card V + d) * Fintype.card I) := by
  have : Nonempty V := hg.nonempty
  have id := rectangle_identity (n := Fintype.card I) (g := Fintype.card V)
    Fintype.card_pos Fintype.card_pos
  intro C h r
  apply clique_sufficient hg _ base C _ r
  rw [Nat.add_mul] at h
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (Fintype.card I) d] at large
  exact max_le (by omega) (by omega)

end Pebbling
