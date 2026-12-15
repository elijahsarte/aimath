import PentagonThirds

namespace Pebbling
open Finset SimpleGraph
variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V} {t : I} {p : ℕ}

theorem flat_bridge {a i j b : I}
    (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (ia : H.Adj i a) (atgt : H.Adj a t) (ij : H.Adj i j)
    (jb : H.Adj j b) (bt : H.Adj b t) (aj : a ≠ j)
    (C : Config (V × I)) (full : layerCost C i = p)
    (single : pairMass (fiberAt C i) = 0)
    (near : p ≤ (∑ x, C (x,a)) + 1)
    (large : p+1 < layerCost C j) (pairs : 2 ≤ pairMass (fiberAt C j)) :
    Solvable (G □ H) C (r,t) := by
  classical
  have n := order_le_rooted_sufficient r base
  have stock (x : V) : 1 ≤ C (x,i) := by
    have upper (z : V) : C (z,i) ≤ 1 := by
      have h := single_le_sum (f := fun v => C (v,i) / 2) (fun _ _ => Nat.zero_le _) (mem_univ z)
      change (∑ v, C (v,i) / 2) = 0 at single
      omega
    by_contra! no
    have h : (∑ z, (C (z,i)+1)/2) < ∑ _ : V, 1 := by
      apply sum_lt_sum
      · intro z _
        have := upper z
        omega
      exact ⟨x,mem_univ _,by omega⟩
    change layerCost C i < _ at h
    simp only [sum_const,card_univ,smul_eq_mul,mul_one] at h
    omega
  by_cases big : 4 ≤ C (r,j)
  · have first := Produces.pairs (G := G □ H)
      (show (G □ H).Adj (r,j) (r,b) from boxProd_adj_right.mpr jb) 2
    apply (Produces.of_le _).trans (first.trans (Produces.move (boxProd_adj_right.mpr bt)))
    rintro ⟨z,l⟩
    by_cases e : (z,l) = (r,j)
    · rw [e]; simpa [pile] using big
    simp [pile,e]
  have away : ∃ x, x ≠ r ∧ 2 ≤ C (x,j) := by
    by_contra! no
    have h : pairMass (fiberAt C j) ≤ ∑ x : V, if x = r then 1 else 0 := by
      apply sum_le_sum
      intro x _
      change C (x,j)/2 ≤ _
      by_cases e : x = r
      · subst x; simp; omega
      have := no x e
      simp [e]; omega
    simp at h
    omega
  obtain ⟨x,xr,px⟩ := away
  let R : Config V := fun z => C (z,j) - pile x 2 z
  have eq : ceilingMass R + 1 = layerCost C j := by
    have one : (∑ z : V, if z = x then 1 else 0 : ℕ) = 1 := by simp
    unfold ceilingMass layerCost
    conv_lhs => rhs; rw [← one]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro z _
    by_cases e : z = x
    · subst z; simp [R,pile]; omega
    simp [R,pile,e]
  have hit := (two R (by omega)).layer H j
  rw [layer_pile] at hit
  have atR := hit.trans (Produces.move (w := (r,i)) (boxProd_adj_right.mpr ij.symm))
  have atX := Produces.move (G := G □ H)
    (show (G □ H).Adj (x,j) (x,i) from boxProd_adj_right.mpr ij.symm)
  have finish (z : V) {D : Config (V × I)}
      (h : Produces (G □ H) D (pile (z,i) 1)) :
      Produces (G □ H) (D + pile (z,i) 1) (pile (z,a) 1) := by
    have k := h.add (Produces.of_le (le_refl (pile (z,i) 1)))
    rw [RootTree.join_pile] at k
    exact k.trans (Produces.move (boxProd_adj_right.mpr ia))
  have extra := (base (fiberAt C a + pile x 1) (by
    simpa [fiberAt,pile,sum_add_distrib] using near)).layer H a
  rw [layer_add,layer_pile,layer_pile] at extra
  have side := ((Produces.of_le (le_refl (layer a (fiberAt C a)))).add (finish x atX)).trans extra
  have both := (finish r atR).add side
  rw [RootTree.join_pile] at both
  apply (Produces.of_le _).trans (both.trans (Produces.move (boxProd_adj_right.mpr atgt)))
  rintro ⟨z,l⟩
  by_cases e : l = i
  · subst l
    have := stock z
    by_cases h : z = x
    · subst z; simpa [pile,layer,ia.ne,ij.ne,xr] using this
    simp [pile,layer,ia.ne,ij.ne,h]; split <;> omega
  by_cases f : l = j
  · subst l
    by_cases h : z = x
    · subst z; simp [layer,pile,e,aj.symm,R]; omega
    simp [layer,pile,e,aj.symm,R,h]
  by_cases g : l = a
  · subst l; simp [layer,pile,e,f,fiberAt]
  simp [layer,pile,e,f,g]

end Pebbling
#print axioms Pebbling.flat_bridge
