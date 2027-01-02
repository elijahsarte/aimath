import TreeProductOdd

namespace Pebbling.RootTree
open Finset SimpleGraph
variable {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {r : V} {p : ℕ} {H : SimpleGraph W} {t : W} {T : Shape}

theorem join_pile {X : Type*} [DecidableEq X] (z : X) (m n : ℕ) :
    pile z m + pile z n = pile z (m+n) := by
  ext x
  by_cases h : x = z <;> simp [pile,h]

theorem twice_many (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (k : ℕ) (D : Config V) (big : k*p < ceilingMass D) :
    Produces G D (pile r (2*k)) := by
  induction k generalizing D with
  | zero =>
    apply Produces.of_le
    intro x
    simp [pile]
  | succ k ih =>
    by_cases hk : k = 0
    · subst k
      simpa using two D (by simpa using big)
    have h := expensive_pair_mass D
    have hp := order_le_rooted_sufficient r base
    rw [Nat.succ_mul] at big
    have mult := Nat.le_mul_of_pos_left p (show 0 < k by omega)
    obtain ⟨Q,fit,size⟩ := subconfig_of_size (fun x => D x/2) p (by change p ≤ pairMass D; omega)
    let R := fun x => D x - 2*Q x
    have cost : ceilingMass R + (∑ x, Q x) = ceilingMass D := by
      unfold ceilingMass
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro x _
      have le : Q x ≤ D x/2 := fit x
      unfold R
      omega
    have part := base Q size.ge
    have hit := (ih R (by omega)).add (part.add part)
    have eq : R + (Q+Q) = D := by
      ext x
      have le : Q x ≤ D x/2 := fit x
      simp only [R,Pi.add_apply]
      omega
    rw [eq,join_pile,join_pile] at hit
    rw [Nat.mul_succ]
    exact hit

def arrived (a : V → Load T) : Config V := fun x => greedy (a x)
def initial (a : V → Load T) := ∑ x, mass (a x)

theorem arrive (G : SimpleGraph V) (l : Layout H T t) (a : V → Load T) :
    Produces (G □ H) (layoutStock l a) (layer t (arrived a)) := by
  have route := Produces.sum univ _ _ fun x _ => column_greedy G x l (a x)
  refine route.trans (Produces.of_le ?_)
  intro ⟨x,j⟩
  by_cases e : j = t <;> simp [Finset.sum_apply,layer,arrived,pile,e]

theorem yield_root (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (l : Layout H T t) (a : V → Load T) :
    ∃ k, Produces (G □ H) (layoutStock l a) (pile (r,t) (2*k)) ∧
      ceilingMass (arrived a) ≤ p*(k+1) := by
  have hp : 0 < p := by
    have h := order_le_rooted_sufficient r base
    exact lt_of_lt_of_le (Fintype.card_pos_iff.mpr ⟨r⟩) h
  let e := ceilingMass (arrived a)
  by_cases empty : e = 0
  · refine ⟨0,Produces.of_le ?_,by change e ≤ _; omega⟩
    intro z
    simp [pile]
  let k := (e-1)/p
  have rem : e-1 < p*(k+1) := Nat.lt_mul_div_succ _ hp
  have le : k*p ≤ e-1 := Nat.div_mul_le_self _ _
  have route := (twice_many base two k (arrived a) (by change _ < e; omega)).layer H t
  rw [layer_pile] at route
  exact ⟨k,(arrive G l a).trans route,by change e ≤ _; omega⟩

omit [DecidableEq V] in
theorem arrive_children {n : ℕ} {f : Fin (n+1) → Shape} (A : Config V)
    (D : ∀ i, V → Load (f i)) :
    (∑ x, arrived (fun x => Load.fork (A x) (fun i => D i x)) x) =
      (∑ x, A x) + ∑ i, pairMass (arrived (D i)) := by
  simp only [arrived,greedy,sum_add_distrib,pairMass]
  rw [sum_comm (f := fun x i => greedy (D i x)/2)]

omit [DecidableEq V] in
theorem initial_children {n : ℕ} {f : Fin (n+1) → Shape} (A : Config V)
    (D : ∀ i, V → Load (f i)) :
    initial (fun x => Load.fork (A x) (fun i => D i x)) =
      (∑ x, A x) + ∑ i, initial (D i) := by
  simp only [initial,mass,sum_add_distrib]
  rw [sum_comm (f := fun x i => mass (D i x))]

theorem sum_credits {n : ℕ} {f : Fin (n+1) → Shape} (s : Fin (n+1) → W)
    (edges : ∀ i, H.Adj (s i) t) (kids : ∀ i, Layout H (f i) (s i))
    (A : Config V) (D : ∀ i, V → Load (f i)) (q : Fin (n+1) → ℕ)
    (hit : ∀ i, Produces (G □ H) (layoutStock (kids i) (D i)) (pile (r,s i) (2*q i))) :
    Produces (G □ H) (layoutStock (.fork s edges kids)
      (fun x => .fork (A x) (fun i => D i x))) (pile (r,t) (∑ i, q i)) := by
  rw [fork_stock]
  have route (i) : Produces (G □ H) (layoutStock (kids i) (D i)) (pile (r,t) (q i)) :=
    (hit i).trans (Produces.pairs (boxProd_adj_right.mpr (edges i)) _)
  have whole := Produces.sum univ _ _ (fun i _ => route i)
  refine (Produces.of_le ?_).trans (whole.trans (Produces.of_le ?_))
  · intro z
    exact Nat.le_add_left _ _
  intro z
  by_cases e : z = (r,t) <;> simp [Finset.sum_apply,pile,e]

end Pebbling.RootTree
#print axioms Pebbling.RootTree.yield_root
#print axioms Pebbling.RootTree.sum_credits
