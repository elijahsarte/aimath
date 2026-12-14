import Dyadic

/-! A column inequality stable under Cartesian products. The distance
argument is explicit, so only additivity on products is used. -/

namespace Pebbling
open Finset

def heightCost {V : Type*} [Fintype V] (h l : V → ℕ) := ∑ v, (h v - l v)

def heightDemand (d : ℕ) := 2^d - 1

def ColumnBound {V : Type*} [Fintype V] (E : V → V → Prop) (dist : V → V → ℕ) :=
  ∀ (h l : V → ℕ), (∃ z, h z = 0) →
    (∀ v, l v ≤ h v) → (∀ v, h v ≤ l v + 1) →
    (∀ u v, E u v → l u ≤ h v) →
    ∀ (r : V) (d : ℕ), heightDemand d ≤
      heightCost h l + ∑ v, heightDemand (d - dist r v - h v)

variable {V W : Type*} [Fintype V] [Fintype W]

theorem column_product {E : V → V → Prop} {F : W → W → Prop}
    {a : V → V → ℕ} {b : W → W → ℕ}
    (first : ColumnBound E a) (second : ColumnBound F b) :
    ColumnBound (fun p q : V × W =>
      (E p.1 q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ F p.2 q.2))
      (fun p q => a p.1 q.1 + b p.2 q.2) := by
  classical
  intro h l zero le step cross r d
  obtain ⟨⟨x, y⟩, hxy⟩ := zero
  have exist (f : V × W → ℕ) (w : W) :=
    exists_min_image univ (fun v => f (v,w)) ⟨x, mem_univ _⟩
  choose u _ hu using exist h
  choose z _ hz using exist l
  let m w := h (u w,w)
  let n w := l (z w,w)
  have hm (v : V) (w : W) : m w ≤ h (v,w) := hu w v (mem_univ _)
  have hn (v : V) (w : W) : n w ≤ l (v,w) := hz w v (mem_univ _)
  have mn (w : W) : n w ≤ m w := (hn (u w) w).trans (le _)
  have ms (w : W) : m w ≤ n w + 1 := (hm (z w) w).trans (step _)
  have mc (i j : W) (e : F i j) : n i ≤ m j :=
    (hn (u j) i).trans (cross (u j,i) (u j,j) (.inr ⟨rfl,e⟩))
  have top := second m n ⟨y, Nat.eq_zero_of_le_zero ((hm x y).trans hxy.le)⟩ mn ms mc r.2 d
  have one (w : W) : m w - n w + heightDemand (d - b r.2 w - m w) ≤
      (∑ v, (h (v,w) - l (v,w))) +
      ∑ v, heightDemand (d - (a r.1 v + b r.2 w) - h (v,w)) := by
    let H v := h (v,w) - m w
    let L v := l (v,w) - m w
    have lo (v : V) : L v ≤ H v := Nat.sub_le_sub_right (le _) _
    have st (v : V) : H v ≤ L v + 1 := by
      have := step (v,w)
      unfold H L
      omega
    have cr (i j : V) (e : E i j) : L i ≤ H j :=
      Nat.sub_le_sub_right (cross (i,w) (j,w) (.inl ⟨e,rfl⟩)) _
    have base := first H L ⟨u w, Nat.sub_self _⟩ lo st cr r.1 (d - b r.2 w - m w)
    have change (v : V) : d - b r.2 w - m w - a r.1 v - H v =
        d - (a r.1 v + b r.2 w) - h (v,w) := by
      have := hm v w
      unfold H
      omega
    simp only [change] at base
    have extra := single_le_sum (f := fun v => m w - l (v,w))
      (fun _ _ => Nat.zero_le _) (mem_univ (z w))
    have pay : m w - n w + heightCost H L ≤ ∑ v, (h (v,w) - l (v,w)) := by
      apply (Nat.add_le_add_right extra (heightCost H L)).trans
      unfold heightCost
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro v _
      unfold H L
      have := hm v w
      omega
    omega
  have all := sum_le_sum (s := univ) (fun w _ => one w)
  rw [sum_add_distrib, sum_add_distrib] at all
  apply top.trans
  unfold heightCost
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, sum_comm, sum_comm (f := fun v w =>
    heightDemand (d - (a r.1 v + b r.2 w) - h (v,w)))]
  exact all

end Pebbling
