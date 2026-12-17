import LinearDemands

/- OpenAI Codex. Rooted order bounds from deletion resilience and a meeting site. -/
namespace Pebbling
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Every occupied source can still reach the root after deletion of
any set of at most k other vertices. -/
def SurvivesAt (G : SimpleGraph V) (r : V) (k : ℕ) : Prop :=
  ∀ (S : Finset V), r ∉ S → S.card ≤ k → ∀ x ∉ S,
    ∃ p : G.Walk x r, p.IsPath ∧ ∀ v ∈ p.support.dropLast, v ∉ S ∧ v ≠ r

theorem robust_pairs (C : Config V) (r : V) (k : ℕ)
    (res : SurvivesAt G r k) (mass : Fintype.card V ≤ ∑ v, C v)
    (bad : ¬Solvable G C r) : k+2 ≤ 2*(∑ v, C v / 2) := by
  classical
  let holes := univ.filter fun v => C v = 0
  have hr : r ∈ holes := by
    simp only [holes,mem_filter,mem_univ,true_and]
    by_contra! h
    exact bad (root_present (Nat.pos_of_ne_zero h))
  have count : (∑ v, C v) + holes.card ≤ 2*(∑ v, C v / 2) + Fintype.card V := by
    have eq : holes.card = ∑ v, if C v = 0 then 1 else 0 := by simp [holes]
    have n : Fintype.card V = ∑ _v : V, (1:ℕ) := by simp
    rw [eq,n,mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    split <;> omega
  by_contra! h
  have pair : ∃ x, 2 ≤ C x := by
    by_contra! small
    have z : (∑ v, C v / 2) = 0 := sum_eq_zero fun v _ => by
      have := small v
      omega
    have := card_pos.mpr ⟨r,hr⟩
    omega
  obtain ⟨x,hx⟩ := pair
  have size : (holes.erase r).card ≤ k := by
    rw [card_erase_of_mem hr]
    omega
  have out : x ∉ holes.erase r := by simp [holes,show C x ≠ 0 by omega]
  obtain ⟨p,hp,avoid⟩ := res (holes.erase r) (notMem_erase _ _) size x out
  apply bad
  apply occupied_walk_solves p hp hx
  intro v hv
  obtain ⟨hout,ne⟩ := avoid v hv
  by_contra! empty
  exact hout (mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_univ _,by omega⟩⟩)

theorem meeting_order (r m : V) (finish : G.Walk m r) (k : ℕ)
    (size : 2 * 2^finish.length ≤ k+3) (res : SurvivesAt G r k)
    (routes : ∀ v, v = m ∨ G.Adj v m ∨ G.Adj v r ∨ v = r)
    (C : Config V) (mass : Fintype.card V ≤ ∑ v, C v) : Solvable G C r := by
  classical
  by_contra bad
  have pair := robust_pairs C r k res mass bad
  have path (v : V) : ∃ w : G.Walk v m, C v / 2 ≤ C v / 2^w.length := by
    rcases routes v with e | e | e | e
    · subst v
      exact ⟨Walk.nil,by simp; omega⟩
    · exact ⟨Walk.cons e Walk.nil,by simp⟩
    · have small : C v < 2 := by
        by_contra! large
        apply bad
        apply Produces.trans _ (Produces.move e)
        apply Produces.of_le
        intro u
        by_cases h : u = v <;> simp [pile,h,large]
      exact ⟨(Walk.cons e finish.reverse),by rw [Nat.div_eq_of_lt small]; exact Nat.zero_le _⟩
    · subst v
      have small : C r = 0 := by
        by_contra! h
        exact bad (root_present (Nat.pos_of_ne_zero h))
      exact ⟨finish.reverse,by simp [small]⟩
  choose w hw using path
  apply bad
  apply meeting_walks_solve C w finish
  have h := sum_le_sum (s := univ) fun v _ => hw v
  omega

#print axioms robust_pairs
#print axioms meeting_order

open scoped Classical in
/-- Cover possible pair sites by the closed neighborhoods of finitely
many meeting sites. A separate route length is allowed for each. -/
theorem meeting_multicover {I : Type*} [Fintype I] [DecidableEq I]
    (r : V) (centers : I → V) (finish : ∀ i, G.Walk (centers i) r)
    (k d : ℕ) (size : 2*(∑ i, (2^(finish i).length-1)) < d*(k+2))
    (res : SurvivesAt G r k)
    (cover : ∀ v, G.Adj v r ∨ v = r ∨ d ≤ ∑ i, (if v = centers i ∨ G.Adj v (centers i) then 1 else 0 : ℕ))
    (C : Config V) (mass : Fintype.card V ≤ ∑ v, C v) : Solvable G C r := by
  classical
  by_contra bad
  have pair := robust_pairs C r k res mass bad
  let stock := fun (i : I) v => if v = centers i ∨ G.Adj v (centers i) then C v / 2 else 0
  have all : d*(∑ v, C v / 2) ≤ ∑ i, ∑ v, stock i v := by
    rw [sum_comm,mul_sum]
    apply sum_le_sum
    intro v _
    rcases cover v with e|e|e
    · by_cases small : C v < 2
      · rw [Nat.div_eq_of_lt small,Nat.mul_zero]
        exact Nat.zero_le _
      exfalso
      apply bad
      apply Produces.trans _ (Produces.move e)
      apply Produces.of_le
      intro u
      by_cases h : u = v <;> simp [pile,h]; omega
    · subst v
      have z : C r = 0 := by
        by_contra! h
        exact bad (root_present (Nat.pos_of_ne_zero h))
      simp [z]
    · apply (Nat.mul_le_mul_right (C v / 2) e).trans
      rw [sum_mul]
      apply sum_le_sum
      intro i _
      unfold stock
      split <;> simp
  have cap : (∑ i, ∑ v, stock i v) ≤ ∑ i, (2^(finish i).length-1) := by
    apply sum_le_sum
    intro i _
    by_contra! enough
    have send (v : V) : Produces G (pile v (C v)) (pile (centers i) (stock i v)) := by
      by_cases h : v = centers i ∨ G.Adj v (centers i)
      · simp only [stock,ite_eq_left h]
        rcases h with e | e
        · subst v
          apply Produces.of_le
          intro x
          by_cases hx : x = centers i <;> simp [pile,hx]; omega
        apply Produces.trans _ (Produces.pairs e _)
        apply Produces.of_le
        intro x
        by_cases hx : x = v <;> simp [pile,hx]; omega
      apply Produces.of_le
      intro x
      simp [stock,h,pile]
    have joint := Produces.sum univ (fun v => pile v (C v))
      (fun v => pile (centers i) (stock i v)) (fun v _ => send v)
    have src : (∑ v, pile v (C v)) = C := by funext x; simp [pile]
    rw [src] at joint
    apply bad
    apply joint.trans
    apply Produces.trans _ (packets_along_walk (finish i) 1)
    apply Produces.of_le
    intro x
    by_cases hx : x = centers i <;> simp [pile,hx]; omega
  have h := Nat.mul_le_mul_left d pair
  rw [← Nat.mul_assoc,Nat.mul_comm d 2,Nat.mul_assoc] at h
  omega

theorem meeting_cover {I : Type*} [Fintype I] [DecidableEq I]
    (r : V) (centers : I → V) (finish : ∀ i, G.Walk (centers i) r)
    (k : ℕ) (size : 2*(∑ i, (2^(finish i).length-1)) < k+2)
    (res : SurvivesAt G r k)
    (cover : ∀ v, G.Adj v r ∨ v = r ∨ ∃ i, v = centers i ∨ G.Adj v (centers i))
    (C : Config V) (mass : Fintype.card V ≤ ∑ v, C v) : Solvable G C r := by
  classical
  apply meeting_multicover r centers finish k 1 (by simpa) res _ C mass
  intro v
  rcases cover v with e|e|⟨i,e⟩
  · exact Or.inl e
  · exact Or.inr (Or.inl e)
  right
  right
  have h := single_le_sum (f := fun j => if v = centers j ∨ G.Adj v (centers j) then 1 else (0:ℕ))
    (fun j _ => Nat.zero_le _) (mem_univ i)
  exact le_trans (by simp [e]) h

#print axioms meeting_multicover
#print axioms meeting_cover
end Pebbling
