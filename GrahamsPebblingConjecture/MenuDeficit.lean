import MenuPacking

namespace Pebbling.Layer.Stable

/-- At most k requests may go unserved. Both multisets retain multiplicity. -/
def CanSkip (e t : Int) (xs : List Point) (ss : List Int) (k : Nat) : Prop :=
  ∃ (jobs : List (Int × List Point)) (unused : List Point) (lost : List Int),
    lost.length ≤ k ∧ (jobs.map Prod.fst ++ lost).Perm ss ∧
    ((jobs.map Prod.snd).flatten ++ unused).Perm xs ∧
    ∀ j ∈ jobs, Suffix e t j.1 j.2

private theorem paid {e t i : Int} (hi : i ≤ e+t)
    (jobs : List (Int × List Point))
    (ok : ∀ j ∈ jobs, Suffix e t j.1 j.2) :
    demand i (jobs.map Prod.fst) ≤ depth e t i (jobs.map Prod.snd).flatten := by
  induction jobs with
  | nil => simp [demand, depth, price]
  | cons j js ih =>
    have tail := ih (fun a ha => ok a (by simp [ha]))
    have one : (if j.1 ≤ i then 1 else 0 : Nat) ≤ depth e t i j.2 := by
      split
      · next h =>
        obtain ⟨a,ha,hit⟩ := ok j (by simp) i h hi
        obtain ⟨l,r,eq⟩ := List.append_of_mem ha
        rw [eq]
        simp [depth, price, hit]
        <;> omega
      · exact Nat.zero_le _
    simp only [List.map_cons, List.flatten_cons, depth, price, demand,
      List.map_append, List.sum_append, List.sum_cons] at one tail ⊢
    omega

private theorem same_sum {l r : List Nat} (p : l.Perm r) : l.sum = r.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ h g => exact h.trans g

theorem CanSkip.bound {e t : Int} {xs : List Point} {ss : List Int} {k : Nat}
    (h : CanSkip e t xs ss k) (i : Int) (hi : i ≤ e+t) :
    demand i ss ≤ depth e t i xs + k := by
  obtain ⟨jobs,unused,lost,hk,ps,px,ok⟩ := h
  have cost := paid hi jobs ok
  have cap (l : List Int) : demand i l ≤ l.length := by
    induction l with
    | nil => simp [demand]
    | cons a l ih =>
      simp only [demand,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
      split <;> omega
  have loss := cap lost
  unfold demand depth price
  rw [← same_sum (ps.map _), ← same_sum (px.map _)]
  simp only [depth,price,demand,List.map_append,List.sum_append] at cost loss ⊢
  omega

theorem demand_drop (i : Int) (ss : List Int) (sorted : ss.Pairwise (· ≤ ·))
    (k : Nat) : demand i (ss.drop k) = demand i ss - k := by
  induction ss generalizing k with
  | nil => simp [demand]
  | cons s ss ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp sorted
    cases k with
    | zero => simp
    | succ k =>
      rw [List.drop_succ_cons, ih tail]
      change _ = ((if s ≤ i then 1 else 0) + demand i ss) - _
      split
      · omega
      · next h =>
        have zero (l : List Int) (hl : ∀ a ∈ l, s ≤ a) : demand i l = 0 := by
          induction l with
          | nil => rfl
          | cons a l recHyp =>
            have ha := hl a (by simp)
            change (if a ≤ i then 1 else 0) + demand i l = 0
            rw [recHyp (fun b hb => hl b (by simp [hb]))]
            split <;> omega
        rw [zero ss head]
        omega

/-- The largest positive shortfall is the exact rejection budget.
    Discarding the earliest requests attains it simultaneously at every split. -/
theorem canSkip_iff (e t : Int) (xs : List Point) (ss : List Int)
    (sorted : ss.Pairwise (· ≤ ·)) (k : Nat) :
    CanSkip e t xs ss k ↔ ∀ i, i ≤ e+t → demand i ss ≤ depth e t i xs + k := by
  refine ⟨fun h => h.bound, fun h => ?_⟩
  obtain ⟨jobs,u,p,q,ok⟩ := pack_suffixes e t xs (ss.drop k)
    (by intro i hi; rw [demand_drop i ss sorted]; have := h i hi; omega)
  refine ⟨jobs,u,ss.take k,by simp; omega,?_,q,ok⟩
  exact (List.perm_append_comm.trans (p.append_left _)).trans
    (List.Perm.of_eq (List.take_append_drop k ss))

end Pebbling.Layer.Stable

