import OddFork

namespace Pebbling.OddArm
open Finset SimpleGraph Row
variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]
    {G : SimpleGraph V} {H : SimpleGraph I} {t j b : I}

def token (x y b : ℕ) := if 2 ≤ x ∧ arm b y < arm b (y+1) then 1 else 0

theorem token_bound (x y b : ℕ) :
    x/2+(y+1)/2+(b+1)/2+token x y b ≤
      2+2*gain y x+2*arm b (y+token x y b) := by
  have l : x/2 ≤ 2*gain y x+1 := by unfold gain; omega
  by_cases e : x/2 ≤ 2*gain y x
  · unfold token arm
    split <;> omega
  have odd : y%2 = 1 := by unfold gain at *; omega
  have pos : 2 ≤ x := by omega
  unfold token arm
  split <;> omega

def capacity (X Y B : Config V) (z : V) := arm (B z) (Y z+token (X z) (Y z) (B z))

theorem allocation (X Y B : Config V) (d : ℕ) :
    ∃ Q W : Config V, (∀ z, Q z ≤ X z/2) ∧
      (∀ z, W z ≤ arm (B z) (Y z+Q z)) ∧
      (∑ z, Q z) ≤ (∑ z, W z) ∧ (∑ z, W z) ≤ d ∧
      ((∑ z, W z) = d ∨
      pairMass X+ceilingMass Y+ceilingMass B+(∑ z, Q z) ≤
        2*Fintype.card V+2*(∑ z, gain (Y z) (X z))+2*(∑ z, W z)) := by
  let L := capacity X Y B
  let k := min d (∑ z, L z)
  obtain ⟨W,fit,count⟩ := subconfig_of_size L k (min_le_right _ _)
  let Q := fun z => if W z = 0 then 0 else token (X z) (Y z) (B z)
  refine ⟨Q,W,?_,?_,?_,by rw [count]; exact min_le_left _ _,?_⟩
  · intro z
    unfold Q token
    split_ifs <;> omega
  · intro z
    by_cases e : W z = 0
    · rw [e]; omega
    simpa only [Q,capacity,ite_eq_right e] using (show W z ≤ capacity X Y B z from fit z)
  · apply sum_le_sum
    intro z _
    unfold Q token
    split_ifs <;> omega
  by_cases done : k = d
  · exact Or.inl (count.trans done)
  right
  have all : (∑ z, L z) = ∑ z, W z := by rw [count]; unfold k at *; omega
  have pay := sum_le_sum (s := univ)
    (f := fun z => X z/2+(Y z+1)/2+(B z+1)/2+Q z)
    (g := fun z => 2+2*gain (Y z) (X z)+2*L z)
    (fun z _ => by
      have h := token_bound (X z) (Y z) (B z)
      unfold L capacity Q
      split <;> omega)
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,smul_eq_mul,all] at pay
  unfold pairMass ceilingMass
  omega

theorem cash (jb : H.Adj j b) (bt : H.Adj b t) (B Y W : Config V)
    (fit : ∀ z, W z ≤ arm (B z) (Y z)) :
    Produces (G □ H) (branch b j B Y) (layer t W) := by
  have pay (z : V) : Produces (G □ H)
      (pile (z,b) (B z)+pile (z,j) (Y z)) (pile (z,t) (W z)) := by
    have h := short_send (G := G □ H) (i := (z,j)) (a := (z,b)) (t := (z,t))
      (boxProd_adj_right.mpr jb) (boxProd_adj_right.mpr bt) (B z) (Y z)
    apply h.trans
    apply Produces.of_le
    intro w
    simp only [pile]
    split
    · exact fit z
    exact le_rfl
  have eq (D : Config V) (l : I) : (∑ z, pile (z,l) (D z)) = layer l D := by
    ext ⟨x,k⟩
    by_cases e : k = l <;> simp [Finset.sum_apply,pile,layer,e]
  have go := Produces.sum univ _ _ fun z _ => pay z
  rwa [sum_add_distrib,eq,eq,eq] at go

end Pebbling.OddArm
