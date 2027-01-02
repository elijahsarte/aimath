import PoolExtract
namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {G : SimpleGraph V} {r : V} {H : SimpleGraph I} {t : I} {p : ℕ}

omit [Fintype V] [DecidableEq V] [Fintype I] in
theorem pool_supply (C : Config (V × I)) (L : Finset I) {u v : I}
    (uv : u ≠ v) (out : u ∉ L) (off : v ∉ L) :
    (∑ k ∈ L,layer k (fiberAt C k)) + (layer u (fiberAt C u) + layer v (fiberAt C v)) ≤ C := by
  intro ⟨x,k⟩
  simp only [Pi.add_apply,Finset.sum_apply,layer,fiberAt,sum_ite_eq]
  by_cases a : k = u
  · subst k; simp [out,uv]
  by_cases b : k = v
  · subst k; simp [off,a]
  by_cases h : k ∈ L <;> simp [a,b,h]

theorem pool_pay (base : ∀ D : Config V, p ≤ ∑ x,D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (C : Config (V × I)) (L : Finset I) {i j u v : I}
    (hi : i ∈ L) (hj : j ∈ L) (ne : i ≠ j)
    (uv : u ≠ v) (ut : H.Adj u t) (vt : H.Adj v t)
    (adj : ∀ k ∈ L, H.Adj k u ∧ H.Adj k v)
    (heavy : ∀ k ∈ L, p < layerCost C k)
    (room : (p-layerCost C u)+(p-layerCost C v)+2 ≤ ∑ k ∈ L, (layerCost C k - p)) :
    Produces (G □ H) C (pile (r,t) 2) := by
  obtain ⟨A,B,sa,sb,send⟩ := pool_extract base two C L hi hj ne adj heavy _ _ room
  have a := complete_gateway base (fiberAt C u) A ut (by change p ≤ layerCost C u + _; omega)
  have b := complete_gateway base (fiberAt C v) B vt (by change p ≤ layerCost C v + _; omega)
  have win := a.add b
  rw [unit_pair] at win
  have step := send.add (Produces.of_le (le_refl
    (layer u (fiberAt C u) + layer v (fiberAt C v))))
  have out : u ∉ L := fun h => (adj u h).1.ne rfl
  have off : v ∉ L := fun h => (adj v h).2.ne rfl
  refine ((Produces.of_le (pool_supply C L uv out off)).trans step).trans ?_
  convert win using 1
  ac_rfl

end Pebbling
#print axioms Pebbling.pool_pay
