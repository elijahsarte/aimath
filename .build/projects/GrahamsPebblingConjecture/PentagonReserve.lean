import PentagonCost
import LateralReserve

namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V} {t : I} {p : ℕ}

omit [Fintype I] in
private theorem lateral_cap {a i j : I} {d : ℕ}
    (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (ia : H.Adj i a) (atgt : H.Adj a t) (ij : H.Adj i j) (aj : a ≠ j)
    (C : Config (V × I)) (fail : ¬ Solvable (G □ H) C (r,t))
    (arm : p+d < layerCost C i + layerCost C a)
    (far : 2*p+d < layerCost C i + layerCost C j)
    (odd : layerCost C i ≤ pairMass (fiberAt C i) + d + 1) :
    layerCost C j + d < 2*p := by
  have le : layerCost C a ≤ ∑ x, C (x,a) := sum_le_sum fun x _ => by omega
  let k := p - layerCost C a
  have small : layerCost C i + layerCost C j ≤ 2*p+k := by
    by_contra! rich
    exact fail (lateral_reserve base two ia atgt ij aj C k
      (by unfold k; omega) (by unfold k; omega) rich)
  unfold k at small
  omega

theorem pentagon_parity {a i j b : I}
    (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (ia : H.Adj i a) (atgt : H.Adj a t) (ij : H.Adj i j)
    (jb : H.Adj j b) (bt : H.Adj b t)
    (it : i ≠ t) (ib : i ≠ b) (aj : a ≠ j) (ab : a ≠ b) (jt : j ≠ t)
    (cover : ∀ x, x = t ∨ x = a ∨ x = i ∨ x = j ∨ x = b)
    (C : Config (V × I)) {d : ℕ} (size : 5*p+d ≤ ∑ y, C y)
    (gap : 2*p ≤ 3*d+2)
    (oi : layerCost C i ≤ pairMass (fiberAt C i) + d + 1)
    (oj : layerCost C j ≤ pairMass (fiberAt C j) + d + 1) :
    Solvable (G □ H) C (r,t) := by
  classical
  by_contra fail
  have left := pentagon_ear_cost base two ia atgt ij jb bt it ib aj ab jt cover C size fail
  have rev (x : I) : x = t ∨ x = b ∨ x = j ∨ x = i ∨ x = a := by
    have := cover x
    tauto
  have right := pentagon_ear_cost base two jb bt ij.symm ia atgt jt aj.symm ib.symm
    ab.symm it rev C size fail
  let S : Finset I := {t,a,b}
  have cut : Sᶜ = {i,j} := by
    ext x
    rcases cover x with rfl|rfl|rfl|rfl|rfl <;>
      simp [S,it,it.symm,ib,ib.symm,aj,aj.symm,ia.ne,ia.ne.symm,
        jt,jt.symm,jb.ne,jb.ne.symm]
  let T : S := ⟨t,by simp [S]⟩
  let g : I → S := fun x => if x = i then ⟨a,by simp [S]⟩ else ⟨b,by simp [S]⟩
  have reach (x) (h : x ∉ S) : H.Adj x (g x).val := by
    have hx := mem_compl.mpr h
    rw [cut,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · simpa [g] using ia
    simpa [g,ij.ne.symm] using jb
  have center (x : S) (ne : x ≠ T) : (H.induce (S : Set I)).Adj x T := by
    have h := x.property
    simp only [S,mem_insert,mem_singleton] at h
    rcases h with e|e|e
    · exact (ne (Subtype.ext e)).elim
    · change H.Adj x.val t; rwa [e]
    change H.Adj x.val t; rwa [e]
  have core (D : Config (V × S)) (big : 3*p ≤ ∑ x, D x) :
      Solvable (G □ H.induce (S : Set I)) D (r,T) := by
    apply centered_product_sufficient G _ r T p center base two D
    have h : S.card = 3 := by simp [S,atgt.ne.symm,bt.ne.symm,ab]
    rwa [Fintype.card_coe,h]
  have far := omitted_layer_cost_of_unsolved G H S g r T C (3*p) (2*p+d)
    (by omega) reach core fail
  rw [cut,sum_pair ij.ne] at far
  have l := lateral_cap base two ia atgt ij aj C fail left far oi
  rw [add_comm (layerCost C i)] at far
  have h := lateral_cap base two jb bt ij.symm ib.symm C fail right far oj
  omega

theorem pentagon_improved {a i j b : I}
    (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (ia : H.Adj i a) (atgt : H.Adj a t) (ij : H.Adj i j)
    (jb : H.Adj j b) (bt : H.Adj b t)
    (it : i ≠ t) (ib : i ≠ b) (aj : a ≠ j) (ab : a ≠ b) (jt : j ≠ t)
    (cover : ∀ x, x = t ∨ x = a ∨ x = i ∨ x = j ∨ x = b)
    (C : Config (V × I)) {d : ℕ} (size : 5*p+d ≤ ∑ y, C y)
    (gap : 2*p ≤ 3*d+2) (order : Fintype.card V ≤ d+1) :
    Solvable (G □ H) C (r,t) := by
  apply pentagon_parity base two ia atgt ij jb bt it ib aj ab jt cover C size gap
  · have h : layerCost C i ≤ pairMass (fiberAt C i) + Fintype.card V :=
      expensive_pair_mass (fiberAt C i)
    omega
  have h : layerCost C j ≤ pairMass (fiberAt C j) + Fintype.card V :=
    expensive_pair_mass (fiberAt C j)
  omega

theorem pentagon_order_bound {a i j b : I}
    (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (ia : H.Adj i a) (atgt : H.Adj a t) (ij : H.Adj i j)
    (jb : H.Adj j b) (bt : H.Adj b t)
    (it : i ≠ t) (ib : i ≠ b) (aj : a ≠ j) (ab : a ≠ b) (jt : j ≠ t)
    (cover : ∀ x, x = t ∨ x = a ∨ x = i ∨ x = j ∨ x = b)
    (C : Config (V × I))
    (size : 5*p + max (2*p/3) (Fintype.card V - 1) ≤ ∑ y, C y) :
    Solvable (G □ H) C (r,t) := by
  exact pentagon_improved base two ia atgt ij jb bt it ib aj ab jt cover C size
    (by omega) (by omega)

end Pebbling
#print axioms Pebbling.pentagon_parity
#print axioms Pebbling.pentagon_improved
#print axioms Pebbling.pentagon_order_bound
