import TreeMoves

namespace Pebbling.RootTree
open Finset

def units : {T : Shape} → Load T → ℕ
  | _, .tip x => (x+1)/2
  | _, .fork x c => (x+1)/2 + ∑ i, units (c i)

inductive Split : {T : Shape} → Load T → Load T → Load T → Prop where
  | tip (x y : ℕ) : Split (.tip (x+y)) (.tip x) (.tip y)
  | fork {n : ℕ} {f : Fin (n+1) → Shape} (x y : ℕ)
      {a b c : ∀ i, Load (f i)} (parts : ∀ i, Split (a i) (b i) (c i)) :
      Split (.fork (x+y) a) (.fork x b) (.fork y c)

variable {T : Shape}

theorem split_units {a b c : Load T} (h : Split a b c) :
    units a ≤ units b + units c := by
  induction h with
  | tip x y => simp only [units]; omega
  | @fork n f x y a b c parts ih =>
    have le := sum_le_sum (s := univ) fun i _ => ih i
    rw [sum_add_distrib] at le
    simp only [units]
    omega

theorem extract (a : Load T) (k : ℕ) (enough : k ≤ greedy a) :
    ∃ b c, Split a b c ∧ greedy b = k ∧ units b ≤ 2^height T * ((k+1)/2) := by
  induction a generalizing k with
  | tip x =>
    change k ≤ x at enough
    refine ⟨.tip k,.tip (x-k),?_,rfl,by simp [units,height]⟩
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
      have bound (i) : units (b i) ≤ 2^m * q i := by
        have he : height (f i) ≤ m := le_sup (f := fun j => height (f j)) (mem_univ i)
        have cost := budget i
        rw [show (2*q i+1)/2 = q i by omega] at cost
        exact cost.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) he))
      have le := sum_le_sum (s := univ) fun i _ => bound i
      rw [← mul_sum,count] at le
      have use : (u+1)/2 ≤ 2^m*u :=
        le_trans (by omega : (u+1)/2 ≤ u) (Nat.le_mul_of_pos_left _ (by positivity))
      have total := Nat.add_le_add use le
      rw [← Nat.mul_add,Nat.add_sub_of_le uk] at total
      change _ ≤ 2^(m+1) * _
      rw [pow_succ,Nat.mul_assoc]
      exact total.trans (Nat.mul_le_mul_left _ (by omega))

theorem extract_pair (a : Load T) (enough : 2 ≤ greedy a) :
    ∃ b c, Split a b c ∧ greedy b = 2 ∧ units a ≤ units c + 2^height T := by
  obtain ⟨b,c,split,hit,le⟩ := extract a 2 enough
  simp at le
  have := split_units split
  exact ⟨b,c,split,hit,by omega⟩

end Pebbling.RootTree
#print axioms Pebbling.RootTree.extract_pair
