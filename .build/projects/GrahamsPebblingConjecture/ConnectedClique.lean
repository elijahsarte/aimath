import Clique

namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [DecidableEq V] [DecidableEq I] [Fintype V] [Fintype I]

/-- A local two-pebble test restricted to configurations missing fewer than k sites. -/
def DenseDouble (G : SimpleGraph V) (r : V) (k : ℕ) : Prop :=
  ∀ D : Config V, Fintype.card V + 2 ≤ ∑ x, D x →
    Fintype.card V < (univ.filter (fun x => 0 < D x)).card + k →
    Produces G D (pile r 2)

theorem dense_clique_bound {G : SimpleGraph V} {p k : ℕ} {r : V}
    (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (dense : DenseDouble G r k) (C : Config (V × I)) (t : I)
    (size : max (p + (Fintype.card I - 1) * Fintype.card V)
      (2 * p + (Fintype.card I - 1) * (Fintype.card V - k) - 1) ≤ ∑ z, C z) :
    Solvable (withClique G I) C (r,t) := by
  by_contra bad
  let g := Fintype.card V
  let b := fun i => ∑ x, C (x,i) / 2
  let o := fun i => ∑ x, C (x,i) % 2
  let B := ∑ i, b i
  let F := fun i => ∑ x, compressed C i x
  have mass (i : I) : F i = B + (b i + o i) := by
    have cell (j : I) (x : V) : sent C i (x,j) =
        C (x,j) / 2 + if j = i then C (x,j) / 2 + C (x,j) % 2 else 0 := by
      by_cases h : j = i <;> simp [sent,h]; omega
    simp only [F, compressed, cell, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
    rw [sum_comm]
  have total : (∑ z, C z) = 2 * B + ∑ i, o i := by
    rw [Fintype.sum_prod_type, sum_comm]
    simp only [B,b,o,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun x _ => by omega
  have small : F t < p := by
    by_contra! h
    have route := (base _ h).layer (⊤ : SimpleGraph I) t
    rw [layer_pile] at route
    exact bad ((compress_legal G C t).trans route)
  have limit (i : I) (hi : i ≠ t) (ho : g < o i + k) : B + b i + o i ≤ g + 1 := by
    by_contra! big
    have occ : o i ≤ (univ.filter (fun x => 0 < compressed C i x)).card := by
      rw [Finset.card_eq_sum_ones, sum_filter]
      apply sum_le_sum
      intro x _
      have h : C (x,i) ≤ compressed C i x := by
        simpa [sent,compressed] using (single_le_sum (f := fun j => sent C i (x,j))
          (fun _ _ => Nat.zero_le _) (mem_univ i))
      split <;> omega
    have route := (dense (compressed C i) (by change g + 2 ≤ F i; rw [mass]; omega)
      (by change g < _; omega)).layer (⊤ : SimpleGraph I) i
    rw [layer_pile] at route
    exact bad (((compress_legal G C i).trans route).trans
      (Produces.move (boxProd_adj_right.mpr ((top_adj i t).mpr hi))))
  have single (i : I) : b i ≤ B :=
    single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have splitB := sum_erase_add univ b (mem_univ t)
  change _ + b t = B at splitB
  have splitO := sum_erase_add univ o (mem_univ t)
  rw [mass] at small
  by_cases cheap : ∀ i ∈ univ.erase t, b i + o i ≤ g
  · have h := sum_le_sum cheap
    rw [sum_add_distrib, sum_const, smul_eq_mul, card_erase_of_mem (mem_univ t), card_univ] at h
    have := (le_max_left _ _).trans size
    unfold g at h
    omega
  · push Not at cheap
    obtain ⟨i,hi,expensive⟩ := cheap
    have large : k < B := by
      have := single i
      by_contra! h
      have bound := limit i (mem_erase.mp hi).1 (by omega)
      have oo : o i ≤ g := by
        simpa [g] using (sum_le_sum (s := univ) (f := fun x => C (x,i) % 2)
          (g := fun _ => 1) (fun x _ => by omega))
      omega
    have cap (j : I) (hj : j ∈ univ.erase t) : o j ≤ g - k := by
      by_contra! h
      have := limit j (mem_erase.mp hj).1 (by omega)
      omega
    have h := sum_le_sum cap
    rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ t), card_univ] at h
    have := (le_max_right _ _).trans size
    unfold g at h
    omega

theorem graham_dense_clique [Nonempty I] {G : SimpleGraph V} {d k : ℕ}
    (base : Sufficient G (Fintype.card V + d)) (dense : ∀ r, DenseDouble G r k)
    (hk : k ≤ Fintype.card V)
    (large : Fintype.card V + 2 * d ≤
      (Fintype.card I - 1) * k + Fintype.card I * d + 1) :
    Sufficient (withClique G I) ((Fintype.card V + d) * Fintype.card I) := by
  intro C size ⟨r,t⟩
  apply dense_clique_bound (fun D h => base D h r) (dense r) C t
  have eq (a : ℕ) : a * Fintype.card I = (Fintype.card I - 1) * a + a := by
    rw [Nat.mul_comm, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (Fintype.card_pos (α := I))]
  rw [Nat.add_mul, eq, Nat.mul_comm d] at size
  have decomp := congrArg ((Fintype.card I - 1) * ·) (Nat.sub_add_cancel hk)
  rw [Nat.mul_add] at decomp
  have hd := eq d
  rw [Nat.mul_comm d] at hd
  omega

end Pebbling
