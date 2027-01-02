import OddFailure
namespace Pebbling.OddFailure
open Finset SimpleGraph
variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I]
    {G : SimpleGraph V} {r : V} {H : SimpleGraph I} {t : I} {p : ℕ}
    {C : Config (V × I)} {X : Finset I} (h : OddFailure G r p H t C X)
include h

theorem shared_pay {Y : Finset I} {i j u : I} (hi : i ∈ Y) (hj : j ∈ Y) (ne : i ≠ j)
    (iu : H.Adj i u) (ju : H.Adj j u) (ut : H.Adj u t)
    (ci : p < layerCost C i) (cj : p < layerCost C j) :
    Solvable (G □ H) (branchStock C Y) (r,t) := by
  apply common_gateway ne iu ju ut
  · have eq : fiberAt (branchStock C Y) i = fiberAt C i := by ext; simp [fiberAt,branchStock,hi]
    rw [eq]
    exact h.two _ ci
  have eq : fiberAt (branchStock C Y) j = fiberAt C j := by ext; simp [fiberAt,branchStock,hj]
  rw [eq]
  exact h.two _ cj

theorem pool_impossible [Fintype I] {L : Finset I} {i j u v : I}
    (sub : L ⊆ X) (hi : i ∈ L) (hj : j ∈ L) (ne : i ≠ j)
    (uv : u ≠ v) (ut : H.Adj u t) (vt : H.Adj v t)
    (adj : ∀ k ∈ L, H.Adj k u ∧ H.Adj k v)
    (heavy : ∀ k ∈ L, p < layerCost C k)
    (via : BranchVia H t (X \ insert u (insert v L))) : False := by
  let Y := insert u (insert v L)
  have ui : u ∉ insert v L := by
    simp [uv,show u ∉ L from fun m => (adj u m).1.ne rfl]
  have vi : v ∉ L := fun m => (adj v m).2.ne rfl
  have mem (k) (hk : k ∈ L) : k ∈ Y := mem_insert_of_mem (mem_insert_of_mem hk)
  have pay := h.shared_pay (mem i hi) (mem j hj) ne (adj i hi).1 (adj j hj).1 ut
    (heavy i hi) (heavy j hj)
  have high := h.residual (insert_subset (h.near u ut) (insert_subset (h.near v vt) sub)) via pay
  rw [card_insert_of_notMem ui,card_insert_of_notMem vi,sum_insert ui,sum_insert vi,
    add_mul,add_mul,add_mul,one_mul] at high
  have strict : layerCost C t < p := by
    by_contra! low
    have route := (h.base (fiberAt C t) (low.trans (sum_le_sum fun x _ => by
      simp only [fiberAt]; omega))).layer H t
    rw [layer_pile] at route
    have hit : Solvable (G □ H) (branchStock C {t}) (r,t) := by
      refine (Produces.of_le ?_).trans route
      intro ⟨x,k⟩
      by_cases e : k = t <;> simp [branchStock,layer,fiberAt,e]
    have off : t ∉ Y := fun ht => h.out
      (insert_subset (h.near u ut) (insert_subset (h.near v vt) sub) ht)
    exact h.bad (two_payments (by simpa using off : Disjoint ({t} : Finset I) Y) hit pay)
  apply h.bad
  apply pool_pay h.base h.two C L hi hj ne uv ut vt adj heavy
  have eq := sum_congr (s₁ := L) rfl fun k hk => Nat.sub_add_cancel (heavy k hk).le
  rw [sum_add_distrib,sum_const,smul_eq_mul] at eq
  change (∑ x ∈ L, (layerCost C x - p)) + L.card*p = ∑ x ∈ L,layerCost C x at eq
  have := h.cheap u ut
  have := h.cheap v vt
  omega

end Pebbling.OddFailure
#print axioms Pebbling.OddFailure.pool_impossible
