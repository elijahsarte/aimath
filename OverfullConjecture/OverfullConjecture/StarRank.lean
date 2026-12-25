module
public import OverfullConjecture.RowPlan
public import OverfullConjecture.StarLayers

@[expose] public section
namespace OverfullConjecture.Quota.Star

variable {I : Type} [DecidableEq I]

private theorem rounded {r n q : Nat} (gap : q+2 ≤ n) (h : q * (r+1) < n*r) :
    (q+1)*(2*r+1) ≤ n*(2*r) := by
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (show q+2 ≤ n from gap)
  subst n
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul] at *
  rw [Nat.mul_left_comm q 2, Nat.mul_left_comm t 2]
  omega

omit [DecidableEq I] in
private theorem incidence_budget (pool : List I) (a : I → Bool)
    (rows : List ((I → Bool) × Nat)) (d : Nat)
    (cap : ∀ i ∈ pool, (rows.filter fun x => x.1 i).length ≤ if a i then d else 0) :
    (rows.map fun x => (pool.filter x.1).length).sum ≤
      (pool.filter a).length*d := by
    induction pool with
    | nil => clear cap; induction rows <;> simp_all
    | cons i xs ih =>
      rw [count_cons]
      have step := Nat.add_le_add (ih fun j hj => cap j (by simp [hj])) (cap i (by simp))
      cases h : a i <;> simpa [h, Nat.succ_mul] using step

omit [DecidableEq I] in
private theorem load_density (pool : List I) (a : I → Bool)
    (rows : List ((I → Bool) × Nat)) (r d q : Nat)
    (child : ∀ x ∈ rows, x.2*(r+1) ≤ (pool.filter x.1).length*r)
    (cap : ∀ i ∈ pool, (rows.filter fun x => x.1 i).length ≤ if a i then d else 0)
    (large : q*d < (rows.map Prod.snd).sum) :
    (q*d+1)*(r+1) ≤ (pool.filter a).length*r*d := by
  have lo : (rows.map Prod.snd).sum*(r+1) ≤
      (rows.map fun x => (pool.filter x.1).length).sum*r := by
    clear cap large
    induction rows with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, Nat.add_mul]
      exact Nat.add_le_add (child x (by simp)) (ih fun y hy => child y (by simp [hy]))
  have hi := incidence_budget pool a rows d cap
  have h := Nat.le_trans lo (Nat.mul_le_mul_right r hi)
  rw [Nat.mul_right_comm _ d r] at h
  exact Nat.le_trans (Nat.mul_le_mul_right (r+1) large) h

omit [DecidableEq I] in
private theorem strict_density (pool : List I) (a : I → Bool)
    (rows : List ((I → Bool) × Nat)) (r d q : Nat)
    (child : ∀ x ∈ rows, x.2*(r+1) ≤ (pool.filter x.1).length*r)
    (cap : ∀ i ∈ pool, (rows.filter fun x => x.1 i).length ≤ if a i then d else 0)
    (large : q*d < (rows.map Prod.snd).sum) :
    q*(r+1) < (pool.filter a).length*r := by
  have h := load_density pool a rows r d q child cap large
  rw [Nat.succ_mul, Nat.mul_right_comm q] at h
  apply Nat.lt_of_not_ge
  intro bad
  have := Nat.mul_le_mul_right d bad
  omega

omit [DecidableEq I] in
private theorem lift_density (pool : List I) (a : I → Bool)
    (rows : List ((I → Bool) × Nat)) (r d q : Nat)
    (child : ∀ x ∈ rows, x.2*(r+1) ≤ (pool.filter x.1).length*r)
    (cap : ∀ i ∈ pool, (rows.filter fun x => x.1 i).length ≤ if a i then d else 0)
    (gap : q+2 ≤ (pool.filter a).length) (large : q*d < (rows.map Prod.snd).sum) :
    (q+1)*(2*r+1) ≤ (pool.filter a).length*(2*r) := by
  exact rounded gap (strict_density pool a rows r d q child cap large)



/-- Every constraint remains hittable after any one index is excluded. -/
def Robust (pool : List I) (ms : List (List I)) : Prop :=
  ∀ m ∈ ms, 2 ≤ (pool.filter fun i => decide (i ∈ m)).length ∧
    ∀ i : I, ∃ j ∈ pool, j ∈ m ∧ j ≠ i

private theorem spare {pool : List I} {ms : List (List I)} {a : I → Bool} {q : Nat}
    (rob : Robust pool ms) (c : LayerBound pool ms a (q+1)) :
    q+2 ≤ (pool.filter a).length := by
  have hit : ∀ m ∈ ms, ∃ j ∈ pool, j ∈ m := by
    intro m hm
    obtain ⟨j,hj⟩ := List.exists_mem_of_length_pos (show 0 <
      (pool.filter fun i => decide (i ∈ m)).length from by have := (rob m hm).1; omega)
    simpa using (show ∃ j, j ∈ pool ∧ j ∈ m from ⟨j, by simpa using hj⟩)
  have pos := c.sound pool (by simp) hit
  obtain ⟨i,hi⟩ := List.exists_mem_of_length_pos (show 0 < (pool.filter a).length by omega)
  have h := c.sound (pool.filter fun j => decide (j ≠ i))
    (fun _ hj => (List.mem_filter.mp hj).1) (by
      intro m hm
      obtain ⟨j,hj,hjm,ne⟩ := (rob m hm).2 i
      exact ⟨j, by simp [hj, ne], hjm⟩)
  have short : ((pool.filter a).filter fun j => decide (j ≠ i)).length <
      (pool.filter a).length := by
    apply Nat.lt_of_not_ge
    intro bad
    have eq := List.filter_sublist.eq_of_length_le bad
    have mem := hi
    rw [← eq] at mem
    simp at mem
  simp only [List.filter_filter, Bool.and_comm] at short h
  omega

theorem BlockBound.density {pool : List I} {ms : List (List I)} {a : I → Bool} {b : Nat}
    (rob : Robust pool ms) (cert : BlockBound pool ms a b) :
    b*3 ≤ (pool.filter a).length*2 := by
  induction cert with
  | zero => simp
  | charge a t pack d q rest src loc cap large tail ih =>
    let u := fun i => a i && t i
    have single : BlockBound pool ms u (q+1) :=
      .charge u t pack d q 0 src (by
        intro m hm i hi him
        obtain ⟨ha,ht⟩ := loc m hm i hi him
        exact ⟨by simp [u,ha,ht], ht⟩) cap large (.zero _)
    let rows := pack.map fun m => ((fun i => decide (i ∈ m)), 1)
    have first := lift_density pool u rows 1 d q (by
      intro x hx
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hx
      simpa using (rob m (src m hm)).1) (by
      intro i hi
      simp only [rows, List.filter_map, List.length_map, Function.comp_def]
      by_cases hu : u i = true
      · rw [ite_eq_left hu]
        exact cap i hi (Bool.and_eq_true_iff.mp hu).2
      rw [ite_eq_right hu]
      simp only [Nat.le_zero, List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro m hm
      simp only [decide_eq_true_eq]
      exact fun him => hu (Bool.and_eq_true_iff.mpr (loc m hm i hi him)))
      (spare rob (.base single)) (by
        have ones : (pack.map fun _ => 1).sum = pack.length := by
          clear src loc cap large single rows
          induction pack <;> simp_all [Nat.add_comm]
        simpa [rows, Function.comp_def, ones] using large)
    have split : (pool.filter u).length +
        (pool.filter fun i => a i && !t i).length = (pool.filter a).length := by
      clear first ih single rob loc cap tail
      induction pool with
      | nil => rfl
      | cons i xs step =>
        cases ha : a i <;> cases ht : t i <;> simp [u, ha, ht] at * <;> omega
    omega



/-- Exactly k levels above the block rules. -/
inductive Ranked (pool : List I) (ms : List (List I)) :
    Nat → (I → Bool) → Nat → Prop where
  | base {a b} (c : BlockBound pool ms a b) : Ranked pool ms 0 a b
  | step {k} (a : I → Bool) (rows : List ((I → Bool) × Nat)) (d q : Nat)
      (children : ∀ x ∈ rows, Ranked pool ms k x.1 x.2)
      (cap : ∀ i ∈ pool, (rows.filter fun x => x.1 i).length ≤ if a i then d else 0)
      (large : q*d < (rows.map Prod.snd).sum) :
      Ranked pool ms (k+1) a (q+1)

theorem Ranked.bound {pool : List I} {ms : List (List I)} {k b : Nat} {a : I → Bool}
    (rob : Robust pool ms) (cert : Ranked pool ms k a b) :
    LayerBound pool ms a b ∧
      b*(2^(k+1)+1) ≤ (pool.filter a).length*2^(k+1) := by
  induction cert with
  | base c => exact ⟨.base c, c.density rob⟩
  | @step k a rows d q children cap large ih =>
    have c := LayerBound.combine a rows d q (fun x hx => (ih x hx).1) cap large
    refine ⟨c, ?_⟩
    rw [Nat.pow_succ 2 (k+1), Nat.mul_comm _ 2]
    exact lift_density pool a rows _ d q (fun x hx => (ih x hx).2) cap (spare rob c) large

theorem Ranked.threshold {pool : List I} {ms : List (List I)} {k b : Nat}
    (rob : Robust pool ms) (cert : Ranked pool ms k (fun _ => true) b)
    (tight : pool.length ≤ b+1) : pool.length ≤ 2^(k+1)+1 := by
  have h := (cert.bound rob).2
  rw [List.filter_eq_self.mpr (by simp), Nat.mul_succ] at h
  have u := Nat.mul_le_mul_right (2^(k+1)) tight
  rw [Nat.succ_mul] at u
  omega

/-- Integral surplus forces a load bound even for mixed child sizes. -/
theorem Ranked.load_bound {pool : List I} {ms : List (List I)} {k d q : Nat}
    {a : I → Bool} {rows : List ((I → Bool) × Nat)}
    (rob : Robust pool ms)
    (children : ∀ x ∈ rows, Ranked pool ms k x.1 x.2)
    (cap : ∀ i ∈ pool, (rows.filter fun x => x.1 i).length ≤ if a i then d else 0)
    (large : q*d < (rows.map Prod.snd).sum) :
    (q*d+1)*(2^(k+1)+1) ≤ (pool.filter a).length*2^(k+1)*d :=
  load_density pool a rows _ d q (fun x hx => ((children x hx).bound rob).2) cap large

/-- At the largest tight clique order the full cyclic load is unavoidable. -/
theorem Ranked.frontier_load {pool : List I} {ms : List (List I)} {k d q : Nat}
    {a : I → Bool} {rows : List ((I → Bool) × Nat)}
    (rob : Robust pool ms)
    (children : ∀ x ∈ rows, Ranked pool ms k x.1 x.2)
    (cap : ∀ i ∈ pool, (rows.filter fun x => x.1 i).length ≤ if a i then d else 0)
    (large : q*d < (rows.map Prod.snd).sum)
    (size : (pool.filter a).length = 2*2^(k+1)+1)
    (tight : q+2 = (pool.filter a).length) :
    2^(k+1)+1 ≤ d := by
  have h := Ranked.load_bound rob children cap large
  have eq : (pool.filter a).length*2^(k+1) = q*(2^(k+1)+1)+1 := by
    rw [← tight, Nat.add_mul, Nat.mul_succ q]
    omega
  rw [eq, Nat.succ_mul, Nat.mul_right_comm q, Nat.succ_mul] at h
  omega

/-- The last aggregation must strictly beat the previous density times q. -/
theorem Ranked.strict {pool : List I} {ms : List (List I)} {k q : Nat} {a : I → Bool}
    (rob : Robust pool ms) (cert : Ranked pool ms (k+1) a (q+1)) :
    q*(2^(k+1)+1) < (pool.filter a).length*2^(k+1) := by
  cases cert with
  | step _ rows d _ children cap large =>
    exact strict_density pool a rows _ d q
      (fun x hx => ((children x hx).bound rob).2) cap large

/-- A uniform family can certify every positive target below its rounding cutoff. -/
theorem Ranked.aggregate {pool : List I} {ms : List (List I)} {k s q : Nat}
    (a : I → Bool) (supports : List (I → Bool))
    (large : q*s < (s-1)*supports.length)
    (children : ∀ u ∈ supports, Ranked pool ms k u (s-1))
    (cap : ∀ i ∈ pool, (supports.filter fun u => u i).length ≤ if a i then s else 0) :
    Ranked pool ms (k+1) a (q+1) := by
  let rows := supports.map fun u => (u, s-1)
  refine Ranked.step a rows s q ?_ ?_ ?_
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    exact children u hu
  · simpa [rows, List.filter_map, Function.comp_def] using cap
  · suffices (rows.map Prod.snd).sum = (s-1)*supports.length by rwa [this]
    simp only [rows, List.map_map, Function.comp_def]
    clear cap children large rows
    induction supports with
    | nil => simp
    | cons u us ih =>
      simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.mul_succ]
      omega

/-- n rows of value s-1 and load at most s certify n-1 when n < 2s.
Cyclic intervals of width s supply such rows on a clique. -/
theorem Ranked.uniform {pool : List I} {ms : List (List I)} {k s : Nat}
    (a : I → Bool) (supports : List (I → Bool))
    (size : 2 ≤ supports.length) (small : supports.length < 2*s)
    (children : ∀ u ∈ supports, Ranked pool ms k u (s-1))
    (cap : ∀ i ∈ pool, (supports.filter fun u => u i).length ≤ if a i then s else 0) :
    Ranked pool ms (k+1) a (supports.length-1) := by
  rw [← show supports.length-2+1 = supports.length-1 by omega]
  apply Ranked.aggregate a supports _ children cap
  rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm s, Nat.one_mul]
  have := Nat.mul_le_mul_right s size
  omega

/-- Every aggregation on the whole pool admits a numerical plan with
the same value and row count, within the incidence budget. -/
theorem Ranked.row_plan {pool : List I} {ms : List (List I)} {k d : Nat}
    {rows : List ((I → Bool) × Nat)}
    (rob : Robust pool ms)
    (children : ∀ x ∈ rows, Ranked pool ms k x.1 x.2)
    (cap : ∀ i ∈ pool, (rows.filter fun x => x.1 i).length ≤ d) :
    ∃ e, RowPlan (2^(k+1)) pool.length rows.length (rows.map Prod.snd).sum e ∧
      (rows.map Prod.snd).sum + e ≤ pool.length*d := by
  have budget := incidence_budget pool (fun _ => true) rows d cap
  rw [List.filter_eq_self.mpr (by simp)] at budget
  suffices ∃ e, RowPlan (2^(k+1)) pool.length rows.length (rows.map Prod.snd).sum e ∧
      (rows.map Prod.snd).sum + e = (rows.map fun x => (pool.filter x.1).length).sum by
    obtain ⟨e,p,eq⟩ := this
    exact ⟨e,p,by rw [eq]; exact budget⟩
  clear budget cap
  induction rows with
  | nil => exact ⟨0, .nil, rfl⟩
  | cons x xs ih =>
    obtain ⟨e,p,eq⟩ := ih fun y hy => children y (by simp [hy])
    have hv := ((children x (by simp)).bound rob).2
    let s := (pool.filter x.1).length
    let r := 2^(k+1)
    change x.2*(r+1) ≤ s*r at hv
    rw [Nat.mul_succ] at hv
    have le : x.2 ≤ s := by
      apply Nat.le_of_not_gt
      intro h
      have := Nat.mul_le_mul_right r (show s ≤ x.2 by omega)
      omega
    have dens : x.2 ≤ r*(s-x.2) := by
      rw [Nat.mul_comm, Nat.sub_mul]
      omega
    have size : x.2+(s-x.2) ≤ pool.length := by
      rw [Nat.add_sub_of_le le]
      exact List.length_filter_le _ _
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.add_comm x.2]
    refine ⟨e+(s-x.2), .cons dens size p, ?_⟩
    unfold s at *
    omega

end OverfullConjecture.Quota.Star
