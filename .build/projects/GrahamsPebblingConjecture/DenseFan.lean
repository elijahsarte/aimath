import ConnectedClique
import Support

namespace Pebbling
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] [Fintype V]

def DenseFan (G : SimpleGraph V) (r : V) (k : ℕ) : Prop :=
  ∀ S : Finset V, Fintype.card V < S.card + k →
    (r ∈ S → ∀ x ∈ S, ∃ p : G.Walk x r, p.IsPath ∧
      ∀ z ∈ p.support.dropLast, z ∈ S) ∧
    (r ∉ S → ∀ x ∈ S, ∀ y ∈ S, ∃ p : G.Walk x r, ∃ q : G.Walk y r,
      p.IsPath ∧ q.IsPath ∧
      (∀ z ∈ p.support.dropLast, z ∈ q.support.dropLast → z = x ∧ x = y) ∧
      ∀ z, z ∈ p.support.dropLast ∨ z ∈ q.support.dropLast → z ∈ S)

theorem DenseFan.double {G : SimpleGraph V} {r : V} {k : ℕ}
    (fan : DenseFan G r k) : DenseDouble G r k := by
  intro D mass occ
  let S := univ.filter (fun x => 0 < D x)
  have mem (x : V) : x ∈ S ↔ 0 < D x := by simp [S]
  obtain ⟨one,two⟩ := fan S occ
  have pair : ∃ x, 2 ≤ D x := by
    by_contra! h
    have a := sum_le_sum (s := univ) (g := fun _ => 1) (fun x _ => Nat.le_of_lt_succ (h x))
    simp at a
    omega
  obtain ⟨x,hx⟩ := pair
  have xs := (mem x).mpr (by omega)
  by_cases hr : r ∈ S
  · by_cases ready : 2 ≤ D r
    · apply Produces.of_le
      intro z
      by_cases h : z = r <;> simp [pile,h,ready]
    have ne : x ≠ r := by intro e; subst x; omega
    obtain ⟨p,hp,inside⟩ := one hr x xs
    have route := (walk_to_empty p).add (Produces.of_le (G := G) (le_refl (pile r 1)))
    have join : pile r 1 + pile r 1 = pile r 2 := by
      ext z
      by_cases h : z = r <;> simp [pile,h]
    rw [join] at route
    apply Produces.trans _ route
    apply Produces.of_le
    intro z
    have count := List.nodup_iff_count_le_one.mp
      (hp.support_nodup.sublist (List.dropLast_sublist _)) z
    have pos : 0 < p.support.dropLast.count z → 0 < D z :=
      fun h => (mem z).mp (inside z (List.count_pos_iff.mp h))
    have endzero : p.support.dropLast.count r = 0 := by
      have nod := hp.support_nodup
      rw [← List.dropLast_append_getLast p.support_ne_nil, p.getLast_support,
        List.nodup_append] at nod
      exact List.count_eq_zero.mpr (fun h => nod.2.2 r h r (by simp) rfl)
    have root := (mem r).mp hr
    by_cases hz : z = r
    · subst z
      simp [pile,Ne.symm ne,endzero]; exact root
    by_cases he : z = x
    · subst z
      simp [pile,ne]
      omega
    simp [pile,hz,he]
    omega
  · have zero : D r = 0 := by rw [mem] at hr; omega
    have second : ∃ y, 2 ≤ D y ∧ (x = y → 4 ≤ D x) := by
      by_contra h
      have small : D x ≤ 3 := by
        by_contra! hbig
        exact h ⟨x,hx,fun _ => hbig⟩
      have bound (z : V) : D z + (if z = r then 1 else 0) ≤
          1 + (if z = x then 2 else 0) := by
        by_cases e : z = r
        · subst z; simp [zero]
        by_cases f : z = x
        · subst z; simp [e]; omega
        have : D z < 2 := by
          by_contra! big
          exact h ⟨z,big,fun eq => (f eq.symm).elim⟩
        simp [e,f]; omega
      have a := sum_le_sum (s := univ) (fun z _ => bound z)
      simp [sum_add_distrib] at a
      omega
    obtain ⟨y,hy,same⟩ := second
    obtain ⟨p,q,hp,hq,share,inside⟩ := two hr x xs y ((mem y).mpr (by omega))
    exact two_paths_produce_pair p q hp hq share
      (fun z h => (mem z).mp (inside z h)) hx hy same

end Pebbling
#print axioms Pebbling.DenseFan.double
#print axioms Pebbling.graham_dense_clique
