module
public import OverfullConjecture.StarRank

@[expose] public section
namespace OverfullConjecture.Quota.Star

variable {I : Type} [DecidableEq I] {pool : List I} {ms : List (List I)}

private def turn (n j t : Nat) := if j+t < n then j+t else j+t-n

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
    rw [← len]
    apply Ranked.uniform (s := s) a ((List.range n).map row) (by omega)
    · rw [Nat.pow_succ 2 (k+1)] at hi
      omega
    · intro u hu
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hu
      replace hj := List.mem_range.mp hj
      apply ih (fun t => f (turn n j t)) _ sl (Nat.min_le_right _ _)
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

/-- For robust systems containing all pairs, the rank threshold is exact. -/
theorem Ranked.clique_iff (k : Nat) (nd : pool.Nodup) (lo : 2 ≤ pool.length)
    (rob : Robust pool ms)
    (pairs : ∀ i ∈ pool, ∀ j ∈ pool, i ≠ j → [i,j] ∈ ms ∨ [j,i] ∈ ms) :
    Ranked pool ms k (fun _ => true) (pool.length-1) ↔ pool.length ≤ 2^(k+1)+1 := by
  refine ⟨fun c => c.threshold rob (by omega), fun hi => ?_⟩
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
  apply Ranked.clique f _ lo hi inj (by simp)
  intro i hi j hj ne
  have mem : ∀ t < pool.length, f t ∈ pool := by
    intro t ht
    simp [f, ht]
  exact pairs _ (mem i hi) _ (mem j hj) (fun e => ne (inj i hi j hj e))

end OverfullConjecture.Quota.Star
