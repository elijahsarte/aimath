import TreeOrdinary

namespace Pebbling.RootTree
open Finset SimpleGraph

variable {T : Shape}

theorem split_mass {a b c : Load T} (h : Split a b c) :
    mass a ≤ mass b + mass c := by
  induction h with
  | tip x y => simp only [mass]; omega
  | @fork n f x y a b c parts ih =>
    have le := sum_le_sum (s := univ) fun i _ => ih i
    rw [sum_add_distrib] at le
    simp only [mass]
    omega

theorem extract_mass (a : Load T) (k : ℕ) (enough : k ≤ greedy a) :
    ∃ b c, Split a b c ∧ greedy b = k ∧ mass b ≤ 2^height T * k := by
  induction a generalizing k with
  | tip x =>
    change k ≤ x at enough
    refine ⟨.tip k,.tip (x-k),?_,rfl,by simp [mass,height]⟩
    have h := Split.tip k (x-k)
    rwa [Nat.add_sub_of_le enough] at h
  | @fork n f x a ih =>
    let u := min x k
    have ux : u ≤ x := min_le_left _ _
    have uk : u ≤ k := min_le_right _ _
    have avail : k-u ≤ ∑ i, greedy (a i)/2 := by
      simp only [greedy] at enough
      unfold u
      omega
    obtain ⟨q,fit,count⟩ := subconfig_of_size (fun i => greedy (a i)/2) _ avail
    have chosen (i) := ih i (2*q i) (by
      have h : q i ≤ greedy (a i)/2 := fit i
      omega)
    choose b c split hit budget using chosen
    refine ⟨.fork u b,.fork (x-u) c,?_,?_,?_⟩
    · have h := Split.fork u (x-u) split
      rwa [Nat.add_sub_of_le ux] at h
    · have one (i) : greedy (b i)/2 = q i := by rw [hit]; omega
      simp only [greedy,one,count]
      omega
    · let m := univ.sup (fun i => height (f i))
      have bound (i) : mass (b i) ≤ 2^(m+1) * q i := by
        have he : height (f i) ≤ m := le_sup (f := fun j => height (f j)) (mem_univ i)
        have cost := budget i
        rw [← Nat.mul_assoc,← pow_succ] at cost
        exact cost.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ he)))
      have le := sum_le_sum (s := univ) fun i _ => bound i
      rw [← mul_sum,count] at le
      have use : u ≤ 2^(m+1)*u := Nat.le_mul_of_pos_left _ (by positivity)
      have total := Nat.add_le_add use le
      rw [← Nat.mul_add,Nat.add_sub_of_le uk] at total
      exact total

variable {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {r : V} {p : ℕ} {H : SimpleGraph W} {t : W}

theorem product_demand (base : ∀ D : Config V, p ≤ ∑ x, D x → Solvable G D r)
    (two : ∀ D : Config V, p < ceilingMass D → Produces G D (pile r 2))
    (l : Layout H T t) (a : V → Load T) (k : ℕ)
    (large : p * (waste T + 1) + k * (2^height T*p) ≤ initial a) :
    Produces (G □ H) (layoutStock l a) (pile (r,t) (k+1)) := by
  induction k generalizing a with
  | zero => exact product_bound base two l a (by simpa using large)
  | succ k ih =>
    have stock : p ≤ ∑ x, arrived a x := by
      have b := sum_le_sum (s := univ) fun x _ => mass_bound (load_profile (a x))
      rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,← mul_sum] at b
      have ord := Nat.mul_le_mul_right (waste T) (order_le_rooted_sufficient r base)
      rw [Nat.mul_add,Nat.mul_one,Nat.succ_mul] at large
      change initial a ≤ _ + 2^height T * ∑ x, arrived a x at b
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^height T by positivity)
      omega
    obtain ⟨Q,fit,size⟩ := subconfig_of_size (arrived a) p stock
    choose b c split hit cost using fun x => extract_mass (a x) (Q x) (fit x)
    have paid := sum_le_sum (s := univ) fun x _ => cost x
    rw [← mul_sum,size] at paid
    have rem : initial a ≤ initial b + initial c := by
      unfold initial
      rw [← sum_add_distrib]
      exact sum_le_sum fun x _ => split_mass (split x)
    rw [Nat.succ_mul] at large
    change initial b ≤ _ at paid
    have next := ih c (by omega)
    have eq : layoutStock l a = layoutStock l b + layoutStock l c := by
      unfold layoutStock
      rw [← sum_add_distrib]
      exact sum_congr rfl fun x _ => column_split x l (split x)
    have send := arrive G l b
    rw [show arrived b = Q from funext hit] at send
    have route := (base Q size.ge).layer H t
    rw [layer_pile] at route
    have both := (send.trans route).add next
    rw [join_pile,Nat.add_comm 1,← eq] at both
    exact both

end Pebbling.RootTree
#print axioms Pebbling.RootTree.product_demand
