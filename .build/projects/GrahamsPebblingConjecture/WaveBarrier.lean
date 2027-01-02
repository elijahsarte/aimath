import WaveLimit
namespace Pebbling
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {r i : V} {A X R : Finset V} {P : Config V}

theorem wave_barrier
    (full : ∀ v, v ≠ r → v ∉ A → 0 < P v)
    (pair : 2 ≤ P i)
    (bad : ¬ Solvable G P r)
    (source : i ∈ R) (live : Produces G P (pile i 2))
    (out : r ∉ A ∪ X) (dis : Disjoint A X) (apart : Disjoint R X)
    (small : A.card + X.card ≤ 4)
    (sep : ∀ u ∈ R, ∀ v, G.Adj u v → v ≠ r → v ∉ A ∧ (v ∈ R ∨ v ∈ X))
    (off : i ∉ insert r (A ∪ X))
    (base : ∀ D : Config V, Fintype.card V+1 ≤ ∑ z,D z → Solvable G D r) : False := by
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
  exact cut.limit (by have := card_le_card sub; omega) avoid initial base

end Pebbling
#print axioms Pebbling.wave_barrier
