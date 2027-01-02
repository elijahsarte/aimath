import MenuCertificate

namespace Pebbling.Layer.Stable

private theorem sum_perm {l r : List Nat} (p : l.Perm r) : l.sum = r.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ a b => exact a.trans b

variable {e t : Int} {xs : List Point} {rs kept lost : List (Int × Nat)} {b : Nat}

/-- Replay a partition in priority order. Equal pairs may be exchanged. -/
theorem replay_partition (ord : Ordered b rs) (p : (kept ++ lost).Perm rs)
    (fit : Fits e t xs (kept.map Prod.fst)) :
    ∃ ys, Plan e t xs false b rs ys lost.length (lost.map Prod.snd).sum ∧
      ys.Perm (kept.map Prod.fst) := by
  induction rs generalizing b kept lost with
  | nil =>
    have := p.length_eq
    simp at this
    obtain ⟨rfl,rfl⟩ := this
    exact ⟨[],.nil,.nil⟩
  | cons a rs ih =>
    have mem := p.symm.mem_iff.mp (List.mem_cons_self (a := a) (l := rs))
    rcases List.mem_append.mp mem with h | h
    · obtain ⟨l,r,rfl⟩ := List.append_of_mem h
      have q : (l ++ a :: r).Perm (a :: (l ++ r)) := List.perm_middle
      have tail := ((q.append_right lost).symm.trans p).cons_inv
      have perm := q.map Prod.fst
      have full : Fits e t xs (a.1 :: (l ++ r).map Prod.fst) := by
        intro i hi
        have u := fit i hi
        unfold demand at u ⊢
        rw [sum_perm (perm.map _)] at u
        exact u
      have sub : Fits e t xs ((l ++ r).map Prod.fst) := by
        intro i hi
        exact Nat.le_trans (Nat.le_add_left _ (if a.1 ≤ i then 1 else 0)) (full i hi)
      obtain ⟨ys,plan,py⟩ := ih ord.2 tail sub
      refine ⟨_,plan.keep ord.1 ?_,(py.cons a.1).trans perm.symm⟩
      intro i hi
      unfold demand
      rw [sum_perm ((py.cons a.1).map _)]
      exact full i hi
    · obtain ⟨l,r,rfl⟩ := List.append_of_mem h
      have q : (l ++ a :: r).Perm (a :: (l ++ r)) := List.perm_middle
      have move : (kept ++ (l ++ a :: r)).Perm (a :: (kept ++ (l ++ r))) :=
        (q.append_left kept).trans List.perm_middle
      obtain ⟨ys,plan,py⟩ := ih ord.2 (move.symm.trans p).cons_inv fit
      rw [q.length_eq, sum_perm (q.map Prod.snd)]
      simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.add_comm a.2]
      exact ⟨ys,plan.drop ord.1 (by simp),py⟩

/-- Any actual disjoint allocation pays at least the certified lost reward,
even if the served requests and the jobs are both supplied out of order. -/
theorem LossBound.allocation {c : Nat} (cert : LossBound e t xs 0 rs c)
    (ord : Ordered 0 rs) (part : (kept ++ lost).Perm rs)
    {jobs : List (Int × List Point)} {unused : List Point}
    (starts : (jobs.map Prod.fst).Perm (kept.map Prod.fst))
    (stock : ((jobs.map Prod.snd).flatten ++ unused).Perm xs)
    (ok : ∀ j ∈ jobs, Suffix e t j.1 j.2) :
    c ≤ (lost.map Prod.snd).sum := by
  have all : CanSkip e t xs (kept.map Prod.fst) 0 :=
    ⟨jobs,unused,[],by simp,by simpa using starts,stock,ok⟩
  obtain ⟨_,plan,_⟩ := replay_partition ord part (fun i hi => all.bound i hi)
  simpa using cert.sound plan

private theorem Plan.partition {ys k c} (p : Plan e t xs true b rs ys k c) :
    ∃ kept lost : List (Int × Nat), (kept ++ lost).Perm rs ∧
      kept.map Prod.fst = ys ∧ lost.length = k ∧ (lost.map Prod.snd).sum = c := by
  induction p with
  | nil => exact ⟨[],[],.nil,rfl,rfl,rfl⟩
  | @keep _ w s _ _ _ _ _ _ _ ih =>
    obtain ⟨l,r,q,h,len,cost⟩ := ih
    exact ⟨(s,w) :: l,r,q.cons _,by simp [h],len,cost⟩
  | @drop _ w s _ _ _ _ _ _ _ ih =>
    obtain ⟨l,r,q,h,len,cost⟩ := ih
    exact ⟨l,(s,w) :: r,List.perm_middle.trans (q.cons _),h,
      by simp [len],by simp [cost,Nat.add_comm]⟩

/-- Matching primal and dual witnesses for ordered requests. -/
theorem certified_allocation (e t : Int) (xs : List Point) (ord : Ordered 0 rs) :
    ∃ (kept lost : List (Int × Nat)) (jobs : List (Int × List Point))
      (unused : List Point), (kept ++ lost).Perm rs ∧
      (jobs.map Prod.fst).Perm (kept.map Prod.fst) ∧
      ((jobs.map Prod.snd).flatten ++ unused).Perm xs ∧
      (∀ j ∈ jobs, Suffix e t j.1 j.2) ∧
      LossBound e t xs 0 rs (lost.map Prod.snd).sum := by
  obtain ⟨ys,k,c,p,_,_⟩ := optimal_plan e t xs rs ord
  obtain ⟨l,r,part,h,_,cost⟩ := p.partition
  obtain ⟨jobs,u,q,stock,ok⟩ := pack_suffixes e t xs ys p.feasible.1
  obtain ⟨a,cert,eq⟩ := p.tight_bound
  simp only [Nat.zero_mul,Nat.add_zero] at eq
  exact ⟨l,r,jobs,u,part,by rw [h]; exact q,stock,ok,by rw [cost,← eq]; exact cert⟩

end Pebbling.Layer.Stable
