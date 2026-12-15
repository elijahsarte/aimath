import LateralSpare
import PentagonFeed
import PentagonMass
import PentagonCost

namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V} {t : I} {p : ℕ}


omit [Fintype I] in
theorem spare_alternative {a i j : I}
    (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (ia : H.Adj i a) (atgt : H.Adj a t) (ij : H.Adj i j) (aj : a ≠ j)
    (C : Config (V × I)) (fail : ¬ Solvable (G □ H) C (r,t))
    (far : 2*p < layerCost C i + layerCost C j) :
    (layerCost C i + layerCost C j + (∑ x, C (x,a)) ≤ 3*p ∧
      (p < layerCost C j → (∑ x, C (x,i)) + 2*(∑ x, C (x,a)) + layerCost C j ≤ 4*p)) ∨
    (∑ x, C (x,i)) + layerCost C j + 2*(∑ x, C (x,a)) ≤ 4*p := by
  let k := p - ∑ x, C (x,a)
  have enough : p ≤ (∑ x, C (x,a)) + k := by unfold k; omega
  by_cases h : k ≤ pairMass (fiberAt C i)
  · have cap : layerCost C i + layerCost C j ≤ 2*p+k := by
      by_contra! rich
      exact fail (lateral_reserve base two ia atgt ij aj C k h enough rich)
    left
    refine ⟨by unfold k at *; omega,?_⟩
    intro heavy
    by_contra! rich
    exact fail (lateral_spare base two ia atgt ij aj C k h enough
      (by unfold k at *; omega) heavy)
  right
  by_contra! high
  have n := order_le_rooted_sufficient r base
  have xj : layerCost C j ≤ pairMass (fiberAt C j) + Fintype.card V :=
    expensive_pair_mass (fiberAt C j)
  exact fail (lateral_top_up base two ia atgt ij aj C k (by omega)
    (by unfold k at *; omega) enough (by unfold k at *; omega))

theorem pentagon_thirds {a i j b : I}
    (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (ia : H.Adj i a) (atgt : H.Adj a t) (ij : H.Adj i j)
    (jb : H.Adj j b) (bt : H.Adj b t)
    (it : i ≠ t) (ib : i ≠ b) (aj : a ≠ j) (ab : a ≠ b) (jt : j ≠ t)
    (cover : ∀ x, x = t ∨ x = a ∨ x = i ∨ x = j ∨ x = b)
    (C : Config (V × I)) {d : ℕ} (size : 5*p+d ≤ ∑ y, C y)
    (gap : 2*p ≤ 3*d+2) :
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
  have l := spare_alternative base two ia atgt ij aj C fail (by omega)
  have h := spare_alternative base two jb bt ij.symm ib.symm C fail (by omega)
  have total := pentagon_mass base ia atgt ij jb bt it ib aj ab jt cover C size fail
  have cost (z : I) : (∑ x, C (x,z)) = pairMass (fiberAt C z) + layerCost C z :=
    RootTree.mass_decompose (fiberAt C z)
  have ci := cost i
  have cj := cost j
  have ca := cost a
  have cb := cost b
  have hi : p < layerCost C i := by
    clear h size total
    rcases l with ⟨l,_⟩|l <;> omega
  have hj : p < layerCost C j := by
    clear l size total
    rcases h with ⟨h,_⟩|h <;> omega
  have li : (∑ x, C (x,i)) + layerCost C j + 2*(∑ x, C (x,a)) ≤ 4*p :=
    l.elim (fun e => by rw [add_right_comm]; exact e.2 hj) id
  have lj : (∑ x, C (x,j)) + layerCost C i + 2*(∑ x, C (x,b)) ≤ 4*p :=
    h.elim (fun e => by rw [add_right_comm]; exact e.2 hi) id
  clear h l size
  omega

theorem pentagon_uniform {a i j b : I}
    (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (ia : H.Adj i a) (atgt : H.Adj a t) (ij : H.Adj i j)
    (jb : H.Adj j b) (bt : H.Adj b t)
    (it : i ≠ t) (ib : i ≠ b) (aj : a ≠ j) (ab : a ≠ b) (jt : j ≠ t)
    (cover : ∀ x, x = t ∨ x = a ∨ x = i ∨ x = j ∨ x = b)
    (C : Config (V × I)) (size : 5*p + 2*p/3 ≤ ∑ y, C y) :
    Solvable (G □ H) C (r,t) :=
  pentagon_thirds base two ia atgt ij jb bt it ib aj ab jt cover C size (by omega)

end Pebbling
#print axioms Pebbling.pentagon_thirds
#print axioms Pebbling.spare_alternative
#print axioms Pebbling.pentagon_uniform
