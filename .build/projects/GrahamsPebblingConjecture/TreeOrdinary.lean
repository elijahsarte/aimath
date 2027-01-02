import TreeYield

namespace Pebbling.RootTree
open Finset SimpleGraph
variable {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {r : V} {p : ℕ} {H : SimpleGraph W} {t : W} {T : Shape}

theorem budget_merge (M p w B E N q k : ℕ) (pos : 1 ≤ M)
    (raw : N ≤ B+E+p*w+p*(M-1)*q)
    (outputs : q ≤ 2*k+1) (cost : E ≤ p*(k+1)) :
    N ≤ B+p*(w+M)+p*(2*M-1)*k := by
  have le := Nat.mul_le_mul_left (p*(M-1)) outputs
  have e : M-1+1=M := by omega
  have f : 2*M-1=2*(M-1)+1 := by omega
  rw [f]
  have a := congrArg (fun x => p*x) e
  change p*(M-1+1) = p*M at a
  nlinarith only [raw,le,cost,a]

omit [DecidableEq V] in
theorem mass_decompose (D : Config V) : (∑ x, D x) = pairMass D + ceilingMass D := by
  unfold pairMass ceilingMass
  rw [← sum_add_distrib]
  exact sum_congr rfl fun x _ => by omega

theorem yield_capacity (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (l : Layout H T t) (a : V → Load T) :
    ∃ k, Produces (G □ H) (layoutStock l a) (pile (r,t) (2*k)) ∧
      initial a ≤ pairMass (arrived a)+p*(waste T+2^height T)+p*(2*2^height T-1)*k ∧
      (¬ Solvable (G □ H) (layoutStock l a) (r,t) →
        initial a ≤ (∑ x, arrived a x) + p*waste T) := by
  induction l with
  | tip t =>
    obtain ⟨k,hit,le⟩ := yield_root base two (Layout.tip (H := H) t) a
    have eq : initial a = ∑ x, arrived a x := by
      apply sum_congr rfl
      intro x _
      unfold arrived
      cases a x
      rfl
    refine ⟨k,hit,?_,by simp [waste,eq]⟩
    rw [eq,mass_decompose]
    simp [waste,height,Nat.mul_add] at le ⊢
    omega
  | @fork n f t s edges kids ih =>
    have parts (x : V) : ∃ A c, a x = Load.fork A c := by
      cases a x with
      | fork u v => exact ⟨u,v,rfl⟩
    choose A c eq using parts
    let D := fun i x => c x i
    have all : a = fun x => Load.fork (A x) (fun i => D i x) := funext eq
    choose q hits budgets unused using (fun i => ih i (D i))
    have credits := sum_credits s edges kids A D q hits
    rw [← all] at credits
    let M := 2^height (Shape.fork n f)
    let Q := ∑ i, q i
    have bound (i) : initial (D i) ≤ pairMass (arrived (D i)) +
        p*(waste (f i)+2^height (f i)) + p*(M-1)*q i := by
      have he : height (f i)+1 ≤ height (.fork n f) :=
        Nat.succ_le_succ (le_sup (f := fun j => height (f j)) (mem_univ i))
      have le : 2*2^height (f i) ≤ M := by
        rw [Nat.mul_comm,← pow_succ]
        exact Nat.pow_le_pow_right (by decide) he
      exact (budgets i).trans (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left p (Nat.sub_le_sub_right le 1))) _)
    have total : initial a ≤ (∑ x, arrived a x)+p*waste (.fork n f)+p*(M-1)*Q := by
      have h := sum_le_sum (s := univ) fun i _ => bound i
      rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum] at h
      rw [all,initial_children,arrive_children,waste]
      unfold Q
      omega
    obtain ⟨k,hit,le⟩ := yield_root base two (Layout.fork s edges kids) a
    let K := max k (Q/2)
    refine ⟨K,?_,?_,?_⟩
    · by_cases hk : Q/2 ≤ k
      · simpa [K,max_eq_left hk] using hit
      refine credits.trans (Produces.of_le ?_)
      intro z
      by_cases hz : z = (r,t) <;> simp [pile,hz,K,max_eq_right (le_of_not_ge hk)]
      unfold Q at *
      omega
    · rw [mass_decompose] at total
      apply budget_merge M p _ _ _ _ Q K (Nat.pow_pos (by decide)) total
      · unfold K; omega
      exact le.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (le_max_left _ _) _))
    · intro bad
      have zero : Q = 0 := by
        by_contra ne
        apply bad
        refine credits.trans (Produces.of_le ?_)
        intro z
        by_cases hz : z = (r,t) <;> simp [pile,hz]
        unfold Q at ne
        omega
      simpa only [zero,Nat.mul_zero,Nat.add_zero] using total

theorem product_bound (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (l : Layout H T t) (a : V → Load T)
    (large : p * (waste T + 1) ≤ initial a) :
    Solvable (G □ H) (layoutStock l a) (r,t) := by
  by_contra bad
  obtain ⟨_,_,_,needed⟩ := yield_capacity base two l a
  have le := needed bad
  rw [Nat.mul_add,Nat.mul_one] at large
  have hit := (base (arrived a) (by omega)).layer H t
  rw [layer_pile] at hit
  exact bad ((arrive G l a).trans hit)

end Pebbling.RootTree
#print axioms Pebbling.RootTree.product_bound
