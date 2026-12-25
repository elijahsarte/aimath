module
public import OverfullConjecture.StarBaseClique

@[expose] public section
namespace OverfullConjecture.Quota.Star

variable {I : Type} [DecidableEq I] {pool : List I} {ms : List (List I)}

private def turn (n j t : Nat) := if j+t < n then j+t else j+t-n

private theorem cyclic {n s k q : Nat} (f : Nat → I) (a : I → Bool)
    (sn : s ≤ n) (large : q*s < (s-1)*n)
    (inj : ∀ i < n, ∀ j < n, f i = f j → i = j)
    (inside : ∀ i < n, a (f i) = true)
    (edges : ∀ i < n, ∀ j < n, i ≠ j → [f i, f j] ∈ ms ∨ [f j, f i] ∈ ms)
    (child : ∀ (g : Nat → I) (u : I → Bool),
      (∀ i < s, ∀ j < s, g i = g j → i = j) →
      (∀ i < s, u (g i) = true) →
      (∀ i < s, ∀ j < s, i ≠ j → [g i, g j] ∈ ms ∨ [g j, g i] ∈ ms) →
      Ranked pool ms k u (s-1)) :
    Ranked pool ms (k+1) a (q+1) := by
  let row := fun j i => decide (i ∈ (List.range s).map fun t => f (turn n j t))
  have mem : ∀ j i, row j i = true ↔ ∃ t < s, f (turn n j t) = i := by
    simp [row]
  have lt : ∀ j < n, ∀ t < s, turn n j t < n := by
    intro j hj t ht
    unfold turn
    split <;> omega
  have unique : ∀ j < n, ∀ t < s, ∀ u < s, turn n j t = turn n j u → t = u := by
    intro j hj t ht u hu
    unfold turn
    split <;> split <;> omega
  have len : ((List.range n).map row).length = n := by simp
  apply Ranked.aggregate (s := s) a ((List.range n).map row)
  · rwa [len]
  · intro u hu
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hu
    replace hj := List.mem_range.mp hj
    apply child (fun t => f (turn n j t)) _
    · intro t ht v hv e
      exact unique j hj t ht v hv (inj _ (lt j hj t ht) _ (lt j hj v hv) e)
    · intro t ht
      exact (mem _ _).mpr ⟨t,ht,rfl⟩
    · intro t ht v hv ne
      exact edges _ (lt j hj t ht) _ (lt j hj v hv) (fun e => ne (unique j hj t ht v hv e))
  · intro i _
    rw [List.filter_map, List.length_map]
    let hits := (List.range n).filter fun j => row j i
    have hit : ∀ j ∈ hits, j < n ∧ ∃ t < s, f (turn n j t) = i := by
      simp [hits, mem]
    by_cases h : hits = []
    · change hits.length ≤ _
      simp [h]
    obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil hits h
    obtain ⟨jn,t,ts,e⟩ := hit j hj
    let x := turn n j t
    have xn : x < n := lt j jn t ts
    rw [← e, inside _ xn, ite_eq_left rfl, e]
    let starts := (List.range s).map fun v => if v ≤ x then x-v else n+x-v
    have sub : hits ⊆ starts := by
      intro b hb
      obtain ⟨bn,v,vs,ev⟩ := hit b hb
      have same : turn n b v = x := inj _ (lt b bn v vs) _ xn (ev.trans e.symm)
      refine List.mem_map.mpr ⟨v,List.mem_range.mpr vs,?_⟩
      unfold turn at same
      split at same <;> split <;> omega
    have nd : hits.Nodup := List.nodup_range.sublist List.filter_sublist
    exact Nat.le_trans (nd.length_le_of_subset sub) (by simp [starts])

/-- An indexed clique inside an available mask. Rows can occur in either order. -/
theorem Ranked.clique {k n : Nat} (f : Nat → I) (a : I → Bool)
    (lo : 2 ≤ n) (hi : n ≤ 2^(k+1)+1)
    (inj : ∀ i < n, ∀ j < n, f i = f j → i = j)
    (inside : ∀ i < n, a (f i) = true)
    (edges : ∀ i < n, ∀ j < n, i ≠ j → [f i, f j] ∈ ms ∨ [f j, f i] ∈ ms) :
    Ranked pool ms k a (n-1) := by
  induction k generalizing n f a with
  | zero =>
    have pair : ∀ i < n, ∀ j < n, i ≠ j → ∃ m ∈ ms, ∀ x, x ∈ m ↔ x = f i ∨ x = f j := by
      intro i hi j hj ne
      rcases edges i hi j hj ne with h | h
      · exact ⟨_, h, by simp⟩
      · exact ⟨_, h, by simp [or_comm]⟩
    obtain ⟨p,hp,ep⟩ := pair 0 (by omega) 1 (by omega) (by decide)
    have a0 := inside 0 (by omega)
    have a1 := inside 1 (by omega)
    apply Ranked.base
    change n ≤ 3 at hi
    by_cases h : n = 2
    · subst n
      refine .charge a a [p] 1 0 0 (by simp [hp]) ?_ ?_ (by simp) (.zero _)
      · simp [ep]
        grind
      · intro i _ _
        exact List.length_filter_le _ _
    have hn : n = 3 := by omega
    subst n
    obtain ⟨q,hq,eq⟩ := pair 1 (by decide) 2 (by decide) (by decide)
    obtain ⟨r,hr,er⟩ := pair 2 (by decide) 0 (by decide) (by decide)
    have a2 := inside 2 (by decide)
    refine .charge a a [p,q,r] 2 1 0 (by simp [hp,hq,hr]) ?_ ?_ (by simp) (.zero _)
    · intro m hm i _ him
      simp at hm
      grind
    · intro i _ _
      have d01 : f 0 ≠ f 1 := fun e => by have := inj 0 (by decide) 1 (by decide) e; omega
      have d02 : f 0 ≠ f 2 := fun e => by have := inj 0 (by decide) 2 (by decide) e; omega
      have d12 : f 1 ≠ f 2 := fun e => by have := inj 1 (by decide) 2 (by decide) e; omega
      simp only [load, List.filter_cons, List.filter_nil]
      split <;> split <;> split <;> simp_all <;> grind
  | succ k ih =>
    let s := min n (2^(k+1)+1)
    have pos : 0 < 2^(k+1) := Nat.pow_pos (by decide)
    have sl : 2 ≤ s := by omega
    have sn : s ≤ n := by omega
    rw [← show n-2+1 = n-1 by omega]
    refine cyclic f a sn ?_ inj inside edges (fun g u => ih g u sl (Nat.min_le_right _ _))
    rw [Nat.pow_succ 2 (k+1)] at hi
    rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm s, Nat.one_mul]
    have := Nat.mul_le_mul_right s lo
    omega

omit [DecidableEq I] in
private theorem enumerate (nd : pool.Nodup) (lo : 2 ≤ pool.length)
    (pairs : ∀ i ∈ pool, ∀ j ∈ pool, i ≠ j → [i,j] ∈ ms ∨ [j,i] ∈ ms) :
    ∃ f : Nat → I, (∀ x ∈ pool, ∃ i < pool.length, f i = x) ∧
      (∀ i < pool.length, ∀ j < pool.length, f i = f j → i = j) ∧
      ∀ i < pool.length, ∀ j < pool.length, i ≠ j → [f i,f j] ∈ ms ∨ [f j,f i] ∈ ms := by
  let f := fun i => if h : i < pool.length then pool[i] else pool[0]'(by omega)
  have inj : ∀ i < pool.length, ∀ j < pool.length, f i = f j → i = j := by
    intro i hi j hj e
    simp [f, hi, hj] at e
    have pw := List.pairwise_iff_getElem.mp nd
    by_cases h : i < j
    · exact False.elim (pw i j hi hj h e)
    by_cases g : j < i
    · exact False.elim (pw j i hj hi g e.symm)
    omega
  refine ⟨f, ?_, inj, ?_⟩
  · intro x hx
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp hx
    exact ⟨i,hi,by simp [f,hi,eq]⟩
  intro i hi j hj ne
  have mem : ∀ t < pool.length, f t ∈ pool := by
    intro t ht
    simp [f, ht]
  exact pairs _ (mem i hi) _ (mem j hj) (fun e => ne (inj i hi j hj e))

/-- For robust systems containing all pairs, the rank threshold is exact. -/
theorem Ranked.clique_iff (k : Nat) (nd : pool.Nodup) (lo : 2 ≤ pool.length)
    (rob : Robust pool ms)
    (pairs : ∀ i ∈ pool, ∀ j ∈ pool, i ≠ j → [i,j] ∈ ms ∨ [j,i] ∈ ms) :
    Ranked pool ms k (fun _ => true) (pool.length-1) ↔ pool.length ≤ 2^(k+1)+1 := by
  refine ⟨fun c => c.threshold rob (by omega), fun hi => ?_⟩
  obtain ⟨f,_,inj,edges⟩ := enumerate nd lo pairs
  apply Ranked.clique f _ lo hi inj (by simp)
  exact edges

private theorem indexed {k q n : Nat} (f : Nat → I) (a : I → Bool)
    (gap : q+2 ≤ n) (h : q*(2^(k+1)+1) < n*2^(k+1))
    (inj : ∀ i < n, ∀ j < n, f i = f j → i = j)
    (inside : ∀ i < n, a (f i) = true)
    (edges : ∀ i < n, ∀ j < n, i ≠ j → [f i,f j] ∈ ms ∨ [f j,f i] ∈ ms) :
    Ranked pool ms (k+1) a (q+1) := by
  let s := min n (2^(k+1)+1)
  have pos : 0 < 2^(k+1) := Nat.pow_pos (by decide)
  have sl : 2 ≤ s := by omega
  have sn : s ≤ n := by omega
  have large : q*s < (s-1)*n := by
    unfold s
    cases Nat.le_total (2^(k+1)+1) n with
    | inl le =>
      rw [Nat.min_eq_right le, Nat.add_sub_cancel, Nat.mul_comm _ n]
      exact h
    | inr le =>
      rw [Nat.min_eq_left le]
      apply Nat.mul_lt_mul_of_pos_right _ (by omega)
      omega
  exact cyclic f a sn large inj inside edges
    (fun g u => Ranked.clique g u sl (Nat.min_le_right _ _))

/-- Complete positive-rank spectrum, including cliques beyond the threshold. -/
theorem Ranked.spectrum (k q : Nat) (nd : pool.Nodup) (lo : 2 ≤ pool.length)
    (rob : Robust pool ms)
    (pairs : ∀ i ∈ pool, ∀ j ∈ pool, i ≠ j → [i,j] ∈ ms ∨ [j,i] ∈ ms) :
    Ranked pool ms (k+1) (fun _ => true) (q+1) ↔
      q+2 ≤ pool.length ∧ q*(2^(k+1)+1) < pool.length*2^(k+1) := by
  constructor
  · intro c
    have all : pool.filter (fun _ => true) = pool :=
      List.filter_eq_self.mpr (by simp)
    refine ⟨?_, by simpa only [all] using c.strict rob⟩
    have b := (c.bound rob).2
    simp only [all, Nat.mul_add, Nat.mul_one] at b
    apply Nat.le_of_not_gt
    intro bad
    have := Nat.mul_le_mul_right (2^(k+1+1)) (show pool.length ≤ q+1 by omega)
    omega
  rintro ⟨gap,h⟩
  obtain ⟨f,_,inj,edges⟩ := enumerate nd lo pairs
  exact indexed f _ gap h inj (by simp) edges

/-- Exact positive-rank row constraints. Zero rows permit padding. -/
inductive CliquePlan (k n : Nat) : Nat → Nat → Nat → Prop where
  | nil : CliquePlan k n 0 0 0
  | cons {m b z v w : Nat} : w ≤ n →
      (0 < v → v+1 ≤ w ∧ (v-1)*(2^(k+1)+1) < w*2^(k+1)) →
      CliquePlan k n m b z → CliquePlan k n (m+1) (b+v) (z+w)

private inductive Intervals (pool : List I) (ms : List (List I)) (k n : Nat) :
    Nat → Nat → Nat → Prop where
  | nil : Intervals pool ms k n 0 0 0
  | cons {m b z v w : Nat} (hw : w ≤ n)
      (child : 0 < v → ∀ (g : Nat → I) (a : I → Bool),
        (∀ i < w, ∀ j < w, g i = g j → i = j) →
        (∀ i < w, a (g i) = true) →
        (∀ i < w, ∀ j < w, i ≠ j → [g i,g j] ∈ ms ∨ [g j,g i] ∈ ms) →
        Ranked pool ms k a v)
      (tail : Intervals pool ms k n m b z) :
      Intervals pool ms k n (m+1) (b+v) (z+w)

private theorem positive {k n m b z : Nat} (p : CliquePlan k n m b z) :
    Intervals pool ms (k+1) n m b z := by
  induction p with
  | nil => exact .nil
  | @cons m b z v w hw hv _ ih =>
    refine .cons hw ?_ ih
    intro pos g a inj inside edges
    obtain ⟨gap,h⟩ := hv pos
    rw [← Nat.sub_add_cancel pos]
    exact indexed g a (by omega) h inj inside edges

private theorem baseIntervals {n m b e : Nat} (p : RowPlan 2 n m b e) :
    Intervals pool ms 0 n m b (b+e) := by
  induction p with
  | nil => exact .nil
  | @cons m b z v e hv hw _ ih =>
    rw [show b+v+(z+e) = b+z+(v+e) by omega]
    refine .cons hw ?_ ih
    intro _ g a inj inside edges
    apply Ranked.base_of_pairs a ((List.range (v+e)).map g)
    · rw [List.Nodup, List.pairwise_map]
      apply List.pairwise_lt_range.imp_of_mem
      intro i j hi hj lt eq
      have := inj i (List.mem_range.mp hi) j (List.mem_range.mp hj) eq
      omega
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
      exact inside j (List.mem_range.mp hj)
    · intro i hi j hj ne
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hi
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hj
      exact edges u (List.mem_range.mp hu) t (List.mem_range.mp ht) (fun h => ne (congrArg g h))
    · simp only [List.length_map, List.length_range]
      omega

/-- Consecutive rows occupy a prefix of the infinite periodic enumeration.
A discarded zero row still advances the cursor. -/
private theorem pack {k n m b z : Nat} (f : Nat → I) (hn : 0 < n)
    (inj : ∀ i < n, ∀ j < n, f i = f j → i = j)
    (edges : ∀ i < n, ∀ j < n, i ≠ j → [f i,f j] ∈ ms ∨ [f j,f i] ∈ ms)
    (plan : Intervals pool ms k n m b z) :
    ∃ (rows : List ((I → Bool) × Nat)) (l j : Nat),
      rows.length ≤ m ∧ (rows.map Prod.snd).sum = b ∧
      (∀ x ∈ rows, Ranked pool ms k x.1 x.2) ∧
      z = l*n+j ∧ j < n ∧
      ∀ i < n, (rows.filter fun x => x.1 (f i)).length ≤ l + if i < j then 1 else 0 := by
  induction plan with
  | nil => exact ⟨[],0,0,by simp [hn]⟩
  | @cons m b z v w hw hv _ ih =>
    obtain ⟨rs,l,j,len,total,children,eq,hj,cap⟩ := ih
    let a := fun x => decide (x ∈ (List.range (w)).map fun t => f (turn n j t))
    have mem : ∀ x, a x = true ↔ ∃ t < w, f (turn n j t) = x := by simp [a]
    have lt : ∀ t < w, turn n j t < n := by
      intro t ht
      unfold turn
      split <;> omega
    have unique : ∀ t < w, ∀ u < w, turn n j t = turn n j u → t = u := by
      intro t ht u hu
      unfold turn
      split <;> split <;> omega
    let out := if v = 0 then rs else (a,v)::rs
    let carry := if j+w < n then 0 else 1
    refine ⟨out,l+carry,turn n j w,?_,?_,?_,?_,by unfold turn; split <;> omega,?_⟩
    · unfold out
      split
      · omega
      · rw [List.length_cons]; omega
    · unfold out
      split <;> simp [*, Nat.add_comm]
    · intro x hx
      unfold out at hx
      split at hx
      · exact children x hx
      next ne =>
        rcases List.mem_cons.mp hx with rfl | hr
        · apply hv (by omega) (fun t => f (turn n j t)) a
          · intro t ht u hu h
            exact unique t ht u hu (inj _ (lt t ht) _ (lt u hu) h)
          · intro t ht
            exact (mem _).mpr ⟨t,ht,rfl⟩
          · intro t ht u hu h
            exact edges _ (lt t ht) _ (lt u hu) (fun c => h (unique t ht u hu c))
        · exact children x hr
    · rw [Nat.add_mul]
      unfold carry turn
      split <;> simp only [Nat.zero_mul, Nat.one_mul] <;> omega
    · intro i hi
      have old := cap i hi
      have inc : (out.filter fun x => x.1 (f i)).length ≤
          (rs.filter fun x => x.1 (f i)).length + if a (f i) then 1 else 0 := by
        unfold out
        split <;> cases h : a (f i) <;> simp [h]
      by_cases hit : a (f i) = true
      · rw [ite_eq_left hit] at inc
        obtain ⟨t,ht,h⟩ := (mem _).mp hit
        have same := inj _ (lt t ht) _ hi h
        unfold turn at same
        unfold carry turn
        split at same <;> split at old <;> split <;> split <;> omega
      · rw [ite_eq_right hit] at inc
        unfold carry turn
        split at old <;> split <;> split <;> omega

private theorem realize {k c b z d : Nat} (nd : pool.Nodup)
    (lo : 2 ≤ pool.length)
    (pairs : ∀ i ∈ pool, ∀ j ∈ pool, i ≠ j → [i,j] ∈ ms ∨ [j,i] ∈ ms)
    (p : Intervals pool ms k pool.length c b z) (hz : z ≤ pool.length*d) :
    ∃ rows : List ((I → Bool) × Nat), rows.length ≤ c ∧
      (rows.map Prod.snd).sum = b ∧
      (∀ x ∈ rows, Ranked pool ms k x.1 x.2) ∧
      ∀ i ∈ pool, (rows.filter fun x => x.1 i).length ≤ d := by
  obtain ⟨f,onto,inj,edges⟩ := enumerate nd lo pairs
  obtain ⟨rows,l,j,len,total,children,eq,_,cap⟩ :=
    pack (pool := pool) f (by omega) inj edges p
  refine ⟨rows,len,total,children,?_⟩
  intro x hx
  obtain ⟨i,hi,rfl⟩ := onto x hx
  have load := cap i hi
  rw [Nat.mul_comm pool.length d] at hz
  by_cases h : l < d
  · split at load <;> omega
  have := Nat.mul_le_mul_right pool.length (show d ≤ l by omega)
  have le : l ≤ d := by
    apply Nat.le_of_not_gt
    intro bad
    have := Nat.mul_lt_mul_of_pos_right bad (show 0 < pool.length by omega)
    omega
  split at load <;> omega

/-- On a robust clique, optimizing a positive-rank family with a row
budget and a maximum load reduces exactly to integer widths and values. -/
theorem Ranked.clique_plan_iff (k m d b : Nat) (nd : pool.Nodup)
    (lo : 2 ≤ pool.length) (rob : Robust pool ms)
    (pairs : ∀ i ∈ pool, ∀ j ∈ pool, i ≠ j → [i,j] ∈ ms ∨ [j,i] ∈ ms) :
    (∃ rows : List ((I → Bool) × Nat), rows.length ≤ m ∧
      (rows.map Prod.snd).sum = b ∧
      (∀ x ∈ rows, Ranked pool ms (k+1) x.1 x.2) ∧
      ∀ i ∈ pool, (rows.filter fun x => x.1 i).length ≤ d) ↔
    ∃ c ≤ m, ∃ z ≤ pool.length*d, CliquePlan k pool.length c b z := by
  constructor
  · rintro ⟨rows,len,rfl,children,cap⟩
    have budget := incidence_budget pool (fun _ => true) rows d cap
    rw [List.filter_eq_self.mpr (by simp)] at budget
    refine ⟨_,len,_,budget,?_⟩
    clear budget len cap
    induction rows with
    | nil => exact .nil
    | cons x xs ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      rw [Nat.add_comm x.2, Nat.add_comm (pool.filter x.1).length]
      refine .cons (List.length_filter_le _ _) ?_ (ih fun y hy => children y (by simp [hy]))
      intro pos
      have cert := children x (by simp)
      have bound := (cert.bound rob).2
      rw [Nat.mul_succ] at bound
      refine ⟨?_,?_⟩
      · apply Nat.le_of_not_gt
        intro bad
        have := Nat.mul_le_mul_right (2^(k+1+1))
          (show (pool.filter x.1).length ≤ x.2 by omega)
        omega
      · have eq : x.2-1+1 = x.2 := by omega
        exact Ranked.strict (q := x.2-1) rob (by rwa [eq])
  rintro ⟨c,hc,z,hz,p⟩
  obtain ⟨rows,len,rest⟩ := realize (pool := pool) nd lo pairs (positive p) hz
  exact ⟨rows,Nat.le_trans len hc,rest⟩

/-- For rank-zero children the density relaxation is exact, even with both
a row limit and a per-index load limit. -/
theorem Ranked.base_plan_iff (m d b : Nat) (nd : pool.Nodup)
    (lo : 2 ≤ pool.length) (rob : Robust pool ms)
    (pairs : ∀ i ∈ pool, ∀ j ∈ pool, i ≠ j → [i,j] ∈ ms ∨ [j,i] ∈ ms) :
    (∃ rows : List ((I → Bool) × Nat), rows.length ≤ m ∧
      (rows.map Prod.snd).sum = b ∧
      (∀ x ∈ rows, Ranked pool ms 0 x.1 x.2) ∧
      ∀ i ∈ pool, (rows.filter fun x => x.1 i).length ≤ d) ↔
    ∃ c ≤ m, ∃ e, RowPlan 2 pool.length c b e ∧ b+e ≤ pool.length*d := by
  constructor
  · rintro ⟨rows,len,rfl,children,cap⟩
    exact ⟨_,len,Ranked.row_plan rob children cap⟩
  rintro ⟨c,hc,e,p,hz⟩
  obtain ⟨rows,len,rest⟩ := realize (pool := pool) nd lo pairs (baseIntervals p) hz
  exact ⟨rows,Nat.le_trans len hc,rest⟩

end OverfullConjecture.Quota.Star
