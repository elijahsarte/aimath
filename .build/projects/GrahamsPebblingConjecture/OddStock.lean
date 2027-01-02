import PentagonDegree

namespace Pebbling.OddStock
open Finset SimpleGraph
variable {V I : Type*} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]
    {G : SimpleGraph V} {H : SimpleGraph I} {r : V}

def quota (m : ℕ) := if m ≤ 4 then 0 else (m-2)/2
def miss (m : ℕ) := 2*quota m+4-m

theorem stock_bound (m : ℕ) :
    m + miss m = 2*quota m+4 ∧ (miss m = 0 ↔ m = 4) ∧
    (3 ≤ quota m → 8 ≤ m ∧ 1 ≤ miss m) := by
  unfold miss quota
  split <;> omega

def stock (D : Config V) := max (ceilingMass D) (min 5 (∑ x, D x))
def amount (C : Config (V × I)) (i : I) := stock (fun x => C (x,i))

omit [DecidableEq V] in
theorem bounds (D : Config V) :
    ceilingMass D ≤ stock D ∧ stock D ≤ ∑ x, D x ∧
    (stock D = 4 → (∑ x, D x) = 4) ∧ (5 < stock D → stock D = ceilingMass D) := by
  have le : ceilingMass D ≤ ∑ x, D x := sum_le_sum fun x _ => by omega
  unfold stock
  omega

theorem pay (f : Row.Frame G r) (D : Config V) :
    Produces G D (pile r (quota (stock D))) := by
  have b := bounds D
  by_cases h : 5 < stock D
  · have route := Row.odd_demand f.ia f.atgt f.ij f.jb f.bt f.it f.ib f.aj f.ab f.jt f.cover
      D (quota (stock D)-1) (by simp [quota,show ¬stock D ≤ 4 by omega]; omega)
    rwa [Nat.sub_add_cancel (show 1 ≤ quota (stock D) by
      simp [quota,show ¬stock D ≤ 4 by omega]; omega)] at route
  by_cases low : stock D ≤ 4
  · apply Produces.of_le
    intro x
    simp [pile,quota,low]
  apply Row.ordinary_demand f.ia f.atgt f.ij f.jb f.bt f.it f.ib f.aj f.ab f.jt f.cover
  rw [show stock D = 5 by omega]
  change 4*1 < _
  omega

omit [Fintype I] in
theorem send (f : Row.Frame G r) (C : Config (V × I))
    {i j : I} (edge : H.Adj i j) (large : 5 < amount C i) (full : miss (amount C j) = 0) :
    ∃ D, Produces (G □ H) C D ∧ ∀ k, amount D k + pile i 1 k = amount C k + pile j 1 k := by
  unfold amount at large full
  let A := fun k x => C (x,k)
  have hi := bounds (A i)
  change 5 < stock (A i) at large
  obtain ⟨x,pair⟩ := frame_pair f (A i) (by omega)
  change 2 ≤ C (x,i) at pair
  let R := C - pile (x,i) 2
  have eq : R + pile (x,i) 2 = C := by
    ext z
    apply Nat.sub_add_cancel
    by_cases e : z = (x,i) <;> simp [e,pile,pair]
  have move := (Produces.of_le (G := G □ H) (le_refl R)).add
    (Produces.move (v := (x,i)) (w := (x,j)) (boxProd_adj_right.mpr edge))
  rw [eq] at move
  refine ⟨_,move,?_⟩
  intro k
  let B := fun u v => (R + pile (x,j) 1) (v,u)
  change stock (B k) + _ = stock (A k) + _
  by_cases e : k = i
  · subst k
    have idn : B i = A i - pile x 2 := by
      ext v
      simp [B,R,A,pile,edge.ne]
    have loss := (remove_pair_mass (A i) x pair).2
    rw [idn,show pile i 1 i = 1 by simp [pile],show pile j 1 i = 0 by simp [pile,edge.ne]]
    have same := hi.2.2.2 large
    unfold stock at *
    omega
  by_cases g : k = j
  · subst k
    have idn : B j = A j + pile x 1 := by
      ext v
      simp [B,R,A,pile,e]
    have four := (stock_bound (stock (A j))).2.1.mp full
    have sum := (bounds (A j)).2.2.1 four
    have five : (∑ v, B j v) = 5 := by
      simp [idn,sum_add_distrib,sum,pile]
    have le := (bounds (B j)).2.1
    simp [pile,e,four]
    unfold stock at le ⊢
    omega
  have idn : B k = A k := by ext v; simp [B,R,A,pile,e,g]
  simp [idn,pile,e,g]

theorem receivers (H : SimpleGraph I) (m : I → ℕ) (i : I) (d : ℕ) [DecidablePred (H.Adj i)]
    (degree : d ≤ (univ.filter (H.Adj i)).card)
    :
    d + miss (m i) ≤ (∑ k, miss (m k)) +
      (univ.filter (fun k => H.Adj i k ∧ miss (m k) = 0)).card := by
  let s := univ.filter (H.Adj i)
  have ne : i ∉ s := by simp [s]
  have h : miss (m i)+(∑ k ∈ s, miss (m k)) ≤ ∑ k, miss (m k) := by
    rw [← sum_insert (f := fun k => miss (m k)) ne]
    exact sum_le_sum_of_subset (subset_univ _)
  have count : s.card ≤ (∑ k ∈ s, miss (m k)) + (s.filter (fun k => miss (m k) = 0)).card := by
    have hcard : (∑ k ∈ s, if miss (m k) = 0 then 1 else 0) = (s.filter (fun k => miss (m k) = 0)).card := by simp
    rw [← hcard,← sum_add_distrib]
    simpa using (sum_le_sum (s := s) (f := fun _ => 1)
      (g := fun k => miss (m k) + if miss (m k) = 0 then 1 else 0)
      (fun k _ => by split <;> omega))
  rw [show univ.filter (fun k => H.Adj i k ∧ miss (m k) = 0) =
    s.filter (fun k => miss (m k) = 0) by simp [s,filter_filter]]
  change d ≤ s.card at degree
  omega
end Pebbling.OddStock
