import TreeYield

namespace Pebbling.Row
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {t a i j b : V}

def arm (a i : ℕ) := (a+i/2)/2

theorem cross_choice (a i j b : ℕ) :
    a+i+j+b ≤ 4*(arm a i + arm b j)+4 ∨
    (2 ≤ j ∧ a+i+j+b ≤ 4*(arm a (i+1) + arm b (j-2))+4) ∨
    (2 ≤ i ∧ a+i+j+b ≤ 4*(arm b (j+1) + arm a (i-2))+4) := by
  by_cases direct : a+i+j+b ≤ 4*(arm a i + arm b j)+4
  · exact Or.inl direct
  right
  have active : a+i/2 = 2*arm a i+1 ∧ b+j/2 = 2*arm b j+1 ∧
      a+b+1 ≤ i%2 + j%2 := by
    unfold arm at *
    omega
  obtain ⟨la,lb,rich⟩ := active
  have total : a+i+j+b ≤ 4*(arm a i + arm b j)+6 := by omega
  have possible : (2 ≤ j ∧ i%2 = 1) ∨ (2 ≤ i ∧ j%2 = 1) := by omega
  have changeArm (x y r s : ℕ) (hx : x+y/2 = 2*r+1)
      (hs : y%2=1) (eq : s = r+1) : arm x (y+1) = s := by unfold arm; omega
  have keepArm (x y r : ℕ) (hx : x+y/2 = 2*r+1) (hy : 2 ≤ y) :
      arm x (y-2) = r := by unfold arm; omega
  rcases possible with ⟨h,e⟩|⟨h,e⟩
  · left
    refine ⟨h,?_⟩
    rw [changeArm _ _ _ _ la e rfl,keepArm _ _ _ lb h]
    omega
  right
  refine ⟨h,?_⟩
  rw [changeArm _ _ _ _ lb e rfl,keepArm _ _ _ la h]
  omega

theorem short_send (ia : G.Adj i a) (atgt : G.Adj a t) (A X : ℕ) :
    Produces G (pile a A + pile i X) (pile t (arm A X)) := by
  have send := Produces.pairs ia (X/2)
  have use := (Produces.of_le (G := G) (show pile i (2*(X/2)) ≤ pile i X from by
    intro z; simp [pile]; split <;> omega)).trans send
  have both := (Produces.of_le (le_refl (pile a A))).add use
  rw [RootTree.join_pile] at both
  exact both.trans ((Produces.of_le (by
    intro z; simp [pile,arm]; split <;> omega)).trans (Produces.pairs atgt (arm A X)))

theorem cross_send (ia : G.Adj i a) (atgt : G.Adj a t) (ij : G.Adj i j)
    (jb : G.Adj j b) (bt : G.Adj b t) (A X Y B : ℕ) (hy : 2 ≤ Y) :
    Produces G (pile a A + pile i X + (pile b B + pile j Y))
      (pile t (arm A (X+1) + arm B (Y-2))) := by
  have prep := (Produces.of_le (le_refl (pile a A + pile i X))).add (Produces.move ij.symm)
  have hold := prep.add (Produces.of_le (le_refl (pile b B + pile j (Y-2))))
  rw [add_assoc (pile a A) (pile i X) (pile i 1),RootTree.join_pile i] at hold
  have release := (short_send ia atgt A (X+1)).add (short_send jb bt B (Y-2))
  rw [RootTree.join_pile] at release
  have eq : pile a A + pile i X + (pile b B + pile j Y) =
      pile a A + pile i X + pile j 2 + (pile b B + pile j (Y-2)) := by
    rw [← Nat.add_sub_of_le hy,← RootTree.join_pile j]
    rw [Nat.add_sub_cancel_left]
    ac_rfl
  rw [eq]
  exact hold.trans release

theorem yield (ia : G.Adj i a) (atgt : G.Adj a t) (ij : G.Adj i j)
    (jb : G.Adj j b) (bt : G.Adj b t) (A X Y B : ℕ) :
    ∃ k : ℕ, A+X+Y+B ≤ 4*k+4 ∧
      Produces G (pile a A + pile i X + (pile b B + pile j Y)) (pile t k) := by
  rcases cross_choice A X Y B with h|⟨hy,h⟩|⟨hx,h⟩
  · have both := (short_send ia atgt A X).add (short_send jb bt B Y)
    rw [RootTree.join_pile] at both
    exact ⟨_,h,both⟩
  · exact ⟨_,h,cross_send ia atgt ij jb bt A X Y B hy⟩
  rw [add_comm (pile a A + pile i X)]
  exact ⟨_,h,cross_send jb bt ij.symm ia atgt B Y X A hx⟩

end Pebbling.Row
#print axioms Pebbling.Row.yield
