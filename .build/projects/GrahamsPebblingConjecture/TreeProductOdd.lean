import TreeLayout

namespace Pebbling.RootTree
open Finset SimpleGraph
variable {W V : Type*} [DecidableEq W] [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {H : SimpleGraph W} {r : V} {p : ℕ}
    {T : Shape} {t : W}

omit [Fintype V] in
theorem layer_double {D : Config V} (t : W)
    (hit : Produces G D (pile r 2)) :
    Produces (G □ H) (layer t D) (pile (r,t) 2) := by
  have h := hit.layer H t
  rwa [layer_pile] at h

omit [Fintype V] in
theorem pair_join (r : V) (t : W) :
    pile (r,t) 1 + pile (r,t) 1 = pile (r,t) 2 := by
  ext z
  by_cases h : z = (r,t) <;> simp [pile,h]

theorem branch_choice {I : Type*} [Fintype I] [DecidableEq I]
    (E B : I → ℕ) (δ : ℕ) (large : (∑ i, B i) + δ < ∑ i, E i) :
    (∃ i j, i ≠ j ∧ B i < E i ∧ B j < E j) ∨ ∃ i, B i + δ < E i := by
  have ex : ∃ i, B i < E i := by
    by_contra! small
    have := sum_le_sum (s := univ) fun i _ => small i
    omega
  obtain ⟨i,hi⟩ := ex
  by_cases second : ∃ j, i ≠ j ∧ B j < E j
  · obtain ⟨j,ne,hj⟩ := second
    exact Or.inl ⟨i,j,ne,hi,hj⟩
  push Not at second
  have bound := sum_le_sum (s := univ.erase i) (f := E) (g := B)
    fun j hj => second j (mem_erase.mp hj).1.symm
  rw [← add_sum_erase univ B (mem_univ i),← add_sum_erase univ E (mem_univ i)] at large
  exact Or.inr ⟨i,by omega⟩

theorem product_odd (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (l : Layout H T t) (a : V → Load T)
    (large : p * (waste T+1) < totalUnits a) :
    Produces (G □ H) (layoutStock l a) (pile (r,t) 2) := by
  induction l with
  | tip t =>
    let A := fun x => topStock (a x)
    have cost : totalUnits a = ceilingMass A := by
      apply sum_congr rfl
      intro x _
      unfold A
      cases a x
      rfl
    have eq : layoutStock (.tip (H := H) t) a = layer t A := by
      have one (x : V) : atColumn x (.tip (H := H) t) (a x) = pile (x,t) (A x) := by
        unfold A
        cases a x
        rfl
      simp only [layoutStock,one]
      ext ⟨x,j⟩
      by_cases e : j = t <;> simp [Finset.sum_apply,pile,layer,e]
    rw [eq]
    apply layer_double t (two A _)
    simpa [waste,cost] using large
  | @fork n f t s edges kids ih =>
    have parts (x : V) : ∃ A c, a x = Load.fork A c := by
      cases a x with
      | fork u v => exact ⟨u,v,rfl⟩
    choose A c eq using parts
    let D := fun i x => c x i
    have all : a = fun x => Load.fork (A x) (fun i => D i x) := funext eq
    rw [all,fork_stock]
    let E := fun i => totalUnits (D i)
    let B := fun i => p*(waste (f i)+2^height (f i))
    have total : totalUnits a = ceilingMass A + ∑ i, E i := by
      rw [all]
      simp only [totalUnits,units,sum_add_distrib,ceilingMass,E]
      rw [sum_comm (f := fun x i => units (D i x))]
    by_cases heavy : p < ceilingMass A
    · refine (Produces.of_le ?_).trans (layer_double t (two A heavy))
      intro z
      exact Nat.le_add_right _ _
    let δ := p - ceilingMass A
    have enough : (∑ i, B i) + δ < ∑ i, E i := by
      rw [total,waste,Nat.mul_add,Nat.mul_one,mul_sum] at large
      unfold B δ
      omega
    have send (i) (b : V → Load (f i)) (high : p*(waste (f i)+1) < totalUnits b) :
        Solvable (G □ H) (layoutStock (kids i) b) (r,t) :=
      (ih i b high).trans (Produces.move (boxProd_adj_right.mpr (edges i)))
    have budget (i) : p*(waste (f i)+1) ≤ B i :=
      Nat.mul_le_mul_left p (Nat.add_le_add_left (Nat.pow_pos (by decide)) _)
    rcases branch_choice E B δ enough with ⟨i,j,ne,hi,hj⟩ | ⟨i,hi⟩
    · have both := (send i (D i) ((budget i).trans_lt hi)).add
        (send j (D j) ((budget j).trans_lt hj))
      rw [pair_join] at both
      refine (Produces.of_le ?_).trans both
      intro z
      simp only [Pi.add_apply,Finset.sum_apply]
      apply le_trans _ (Nat.le_add_left _ _)
      have h := sum_le_sum_of_subset (f := fun k => layoutStock (kids k) (D k) z)
        (subset_univ ({i,j} : Finset _))
      simpa [ne] using h
    have room := branch_budget (waste (f i)+1) (2^height (f i)) p δ (Nat.sub_le _ _)
      (Nat.pow_pos (by decide))
    rw [show waste (f i)+1+2^height (f i)-1 = waste (f i)+2^height (f i) by rw [Nat.add_right_comm,Nat.add_sub_cancel]] at room
    obtain ⟨b,pull,high⟩ := pull_pairs _ p (order_le_rooted_sufficient r base)
      (fun z => scalar_odd z) δ (D i) (room.trans_lt hi)
    obtain ⟨Q,count,legal⟩ := pull_legal G (kids i) (edges i) pull
    have target : p ≤ ∑ x, (A+Q) x := by
      have le : ceilingMass A ≤ ∑ x, A x :=
        sum_le_sum fun x _ => by omega
      simp only [Pi.add_apply,sum_add_distrib,count]
      unfold δ
      omega
    have first := (base _ target).layer H t
    rw [layer_pile,layer_add] at first
    have both := first.add (send i b high)
    rw [pair_join,add_assoc] at both
    have init := (Produces.of_le (G := G □ H) (le_refl (layer t A))).add legal
    refine (Produces.of_le ?_).trans (init.trans both)
    intro z
    simp only [Pi.add_apply,Finset.sum_apply]
    exact Nat.add_le_add_left (single_le_sum (f := fun j => layoutStock (kids j) (D j) z)
      (fun _ _ => Nat.zero_le _) (mem_univ i)) _

end Pebbling.RootTree
#print axioms Pebbling.RootTree.product_odd
