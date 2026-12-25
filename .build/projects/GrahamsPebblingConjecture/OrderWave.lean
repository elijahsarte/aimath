import WaveLimit
namespace Pebbling.WaveCut
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {r i : V} {A X : Finset V} {P Q : Config V}

theorem limit_order (h : WaveCut G r A X P Q)
    (count : A.card + X.card ≤ 5) (outside : i ∉ insert r (A ∪ X))
    (source : Produces G Q (pile i 2))
    (base : ∀ D : Config V, Fintype.card V ≤ ∑ z,D z → Solvable G D r) : False := by
  classical
  let Z := insert r (A ∪ X)
  have card : Z.card ≤ 6 := by
    rw [show Z = insert r (A ∪ X) from rfl,card_insert_of_notMem h.out,
      card_union_of_disjoint h.dis]
    omega
  let B : Config V := fun z => (if z ∈ Z then 0 else 1) + pile i 6 z
  have mass : Fintype.card V ≤ ∑ z,B z := by
    have eq : (∑ z,if z ∈ Z then 0 else 1 : ℕ) + Z.card = Fintype.card V := by
      have ind : (∑ z,if z ∈ Z then 1 else 0 : ℕ) = Z.card := by simp
      conv_lhs => rhs; rw [← ind]
      rw [← sum_add_distrib]
      have point (z : V) : (if z ∈ Z then 0 else 1)+(if z ∈ Z then 1 else 0) = (1 : ℕ) := by split <;> rfl
      simp [point]
    simp [B,sum_add_distrib,pile]
    omega
  have lim := parityPotential_solvable (cost G r A X P Q) (fee r A X)
    small h.edge (base B mass)
  have atRoot : fee r A X r = 8 := by simp [fee]
  rw [atRoot] at lim
  let W := cost G r A X P Q
  let O := fee r A X
  change 8 ≤ ∑ v, (2*W v*(B v/2)+O v*(B v%2)) at lim
  have point (v : V) : 2*W v*(B v/2)+O v*(B v%2) = pile i 6 v := by
    by_cases e : v = i
    · subst v
      simp only [mem_insert,mem_union,not_or] at outside
      simp [W,O,cost,fee,B,Z,pile,outside.1,outside.2.1,outside.2.2,source]
    by_cases z : v ∈ Z
    · simp [B,z,pile,e]
    have out := z
    simp only [Z,mem_insert,mem_union,not_or] at out
    simp [B,z,pile,e,O,fee,out.1,out.2.1,out.2.2]
  simp_rw [point] at lim
  simp [pile] at lim

end Pebbling.WaveCut
#print axioms Pebbling.WaveCut.limit_order
namespace Pebbling
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {r i : V} {A X R : Finset V} {P : Config V}

theorem order_barrier
    (full : ∀ v, v ≠ r → v ∉ A → 0 < P v)
    (pair : 2 ≤ P i)
    (bad : ¬ Solvable G P r)
    (source : i ∈ R) (live : Produces G P (pile i 2))
    (out : r ∉ A ∪ X) (dis : Disjoint A X) (apart : Disjoint R X)
    (small : A.card + X.card ≤ 5)
    (sep : ∀ u ∈ R, ∀ v, G.Adj u v → v ≠ r → v ∉ A ∧ (v ∈ R ∨ v ∈ X))
    (off : i ∉ insert r (A ∪ X))
    (base : ∀ D : Config V, Fintype.card V ≤ ∑ z,D z → Solvable G D r) : False := by
  classical
  let Y := X.filter (fun v => Produces G P (pile v 2))
  have sub : Y ⊆ X := filter_subset _ _
  let Q : Config V := fun z => if z ∈ insert r (A ∪ Y) then 0 else if z = i then 2 else 1
  have keep : Q ≤ P := by
    intro z
    change Q z ≤ P z
    unfold Q
    split
    · omega
    next miss =>
      simp only [mem_insert,mem_union,not_or] at miss
      split
      · rename_i e
        subst z
        exact pair
      exact full z miss.1 miss.2.1
  have avoid : i ∉ insert r (A ∪ Y) := by
    simp only [mem_insert,mem_union,not_or] at off ⊢
    exact ⟨off.1,off.2.1,fun h => off.2.2 (sub h)⟩
  have initial : Produces G Q (pile i 2) := by
    apply Produces.of_le
    intro z
    by_cases e : z = i
    · subst z; simp only [Q,avoid,ite_false]; simp [pile]
    simp [pile,e]
  have stop (a) (ha : a ∈ A) : ¬ Solvable G Q a := by
    let F := R.filter (fun v => Produces G P (pile v 2))
    let w (v) : ℕ := if v ∈ A then 4 else if v ∈ F then 1 else 2
    let o (v) : ℕ := if v ∈ A then 4 else if v ∈ Y then 2 else 0
    have low (v) : o v ≤ w v := by
      have ne : v ∈ F → v ∉ Y := fun f y => disjoint_left.mp apart (mem_filter.mp f).1 (sub y)
      unfold o w
      split_ifs <;> first | omega | tauto
    have edge {u v} (e : G.Adj u v) : 2*w v ≤ 2*w u + o v := by
      by_cases hu : u ∈ F
      · obtain ⟨hu,hit⟩ := mem_filter.mp hu
        have vr : v ≠ r := fun eq => bad (hit.trans (Produces.move (eq ▸ e)))
        obtain ⟨va,dest⟩ := sep u hu v e vr
        have pay := wave_edge e (full v vr va) hit
        have alt : v ∈ F ∨ v ∈ Y := dest.imp (fun h => mem_filter.mpr ⟨h,pay⟩)
          (fun h => mem_filter.mpr ⟨h,pay⟩)
        unfold w o
        split_ifs <;> first | omega | tauto
      unfold w o
      split_ifs <;> omega
    intro sol
    have b := parityPotential_solvable w o low edge sol
    have root : o a = 4 := by simp [o,ha]
    rw [root] at b
    change 4 ≤ ∑ v,(2*w v*(Q v/2)+o v*(Q v%2)) at b
    have point (v : V) : 2*w v*(Q v/2)+o v*(Q v%2) = pile i 2 v := by
      by_cases eq : v = i
      · subst v
        have fi : i ∈ F := mem_filter.mpr ⟨source,live⟩
        have ia : i ∉ A := fun z => off (mem_insert_of_mem (mem_union_left _ z))
        simp only [Q,avoid,ite_false]; simp [w,fi,ia,pile]
      by_cases bound : v ∈ insert r (A ∪ Y)
      · simp only [Q,bound,ite_true]; simp [pile,eq]
      have m := bound
      simp only [mem_insert,mem_union,not_or] at m
      simp only [Q,bound,ite_false]; simp [eq,o,m.2.1,m.2.2,pile]
    simp_rw [point] at b
    simp [pile] at b
  have cut : WaveCut G r A Y P Q := by
    refine ⟨fun h => out (union_subset_union (Subset.refl A) sub h),
      dis.mono_right sub,full,?_,fun _ h => (mem_filter.mp h).2,keep,bad,stop⟩
    intro v vr va vy
    simp [Q,vr,va,vy]; split <;> omega
  exact cut.limit_order (by have := card_le_card sub; omega) avoid initial base

end Pebbling
#print axioms Pebbling.order_barrier
