module
public import OverfullConjecture.StarRank

@[expose] public section
namespace OverfullConjecture.Quota.Star

variable {I : Type} [DecidableEq I] {pool : List I} {ms : List (List I)}

/-- Peel one triangle per two units, finishing an odd target with one edge. -/
theorem Ranked.base_of_pairs (a : I → Bool) (xs : List I) (b : Nat)
    (nd : xs.Nodup) (inside : ∀ i ∈ xs, a i = true)
    (pairs : ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → [i,j] ∈ ms ∨ [j,i] ∈ ms)
    (budget : 3*b ≤ 2*xs.length) : Ranked pool ms 0 a b := by
  induction b using Nat.strongRecOn generalizing xs a with
  | ind b ih =>
    match b with
    | 0 => exact .base (.zero _)
    | b+1 =>
      obtain ⟨x,y,ys,rfl⟩ : ∃ x y ys, xs = x :: y :: ys := by
        match xs with
        | [] | [_] => simp at budget <;> omega
        | _ :: _ :: _ => exact ⟨_,_,_,rfl⟩
      have pair : ∀ i ∈ x :: y :: ys, ∀ j ∈ x :: y :: ys, i ≠ j →
          ∃ m ∈ ms, ∀ u, u ∈ m ↔ u = i ∨ u = j := by
        intro i hi j hj ne
        rcases pairs i hi j hj ne with h | h
        · exact ⟨_,h,by simp⟩
        · exact ⟨_,h,by simp [or_comm]⟩
      simp only [List.nodup_cons, List.mem_cons, not_or] at nd
      obtain ⟨p,hp,ep⟩ := pair x (by simp) y (by simp) nd.1.1
      have ax := inside x (by simp)
      have ay := inside y (by simp)
      apply Ranked.base
      cases b with
      | zero =>
        refine .charge a a [p] 1 0 0 (by simp [hp]) ?_ ?_ (by simp) (.zero _)
        · simp [ep]
          grind
        · intro i _ _
          exact List.length_filter_le _ _
      | succ b =>
        cases ys with
        | nil => simp at budget <;> omega
        | cons z zs =>
          simp only [List.mem_cons, not_or, List.nodup_cons] at nd
          obtain ⟨q,hq,eq⟩ := pair y (by simp) z (by simp) nd.2.1.1
          obtain ⟨r,hr,er⟩ := pair x (by simp) z (by simp) nd.1.2.1
          have az := inside z (by simp)
          let t := fun i => decide (i ∈ [x,y,z])
          have tail := ih b (by omega) (fun i => a i && !t i) zs nd.2.2.2 (by
            intro i hi
            have ai := inside i (by simp [hi])
            simp [ai,t]
            grind) (by
            intro i hi j hj
            exact pairs i (by simp [hi]) j (by simp [hj])) (by
            simp only [List.length_cons] at budget
            omega)
          cases tail with
          | base cert =>
            rw [show b+1+1 = 1+1+b by omega]
            refine .charge a t [p,q,r] 2 1 b (by simp [hp,hq,hr]) ?_ ?_ (by simp) cert
            · intro m hm i _ him
              simp at hm
              simp [t]
              grind
            · intro i _ _
              simp only [load, List.filter_cons, List.filter_nil]
              split <;> split <;> split <;> simp_all <;> grind

/-- Exact rank-zero spectrum on any available induced clique. -/
theorem Ranked.base_iff (a : I → Bool) (b : Nat) (nd : pool.Nodup)
    (rob : Robust pool ms)
    (pairs : ∀ i ∈ pool.filter a, ∀ j ∈ pool.filter a,
      i ≠ j → [i,j] ∈ ms ∨ [j,i] ∈ ms) :
    Ranked pool ms 0 a b ↔ 3*b ≤ 2*(pool.filter a).length := by
  constructor
  · intro c
    have h := (c.bound rob).2
    change b*3 ≤ (pool.filter a).length*2 at h
    omega
  exact base_of_pairs a _ b (nd.filter _) (fun _ h => (List.mem_filter.mp h).2) pairs

end OverfullConjecture.Quota.Star
