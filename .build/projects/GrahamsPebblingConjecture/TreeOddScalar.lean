import TreePull

namespace Pebbling.RootTree
open Finset

theorem odd_scalar_bound {T : Shape} (a : Load T) :
    units a ≤ waste T + 1 + 2^height T * (greedy a / 2) := by
  induction a with
  | tip x => simp [units,greedy,height,waste]; omega
  | @fork n f x a ih =>
    let m := univ.sup fun i => height (f i)
    let M := 2^m
    let y := fun i => greedy (a i)/2
    let w := fun i => waste (f i) + 2^height (f i)
    have pos : 1 ≤ M := Nat.pow_pos (by decide)
    have one (i) : units (a i) ≤ w i + M * y i := by
      have he : height (f i) ≤ m := le_sup (f := fun j => height (f j)) (mem_univ i)
      have h : 2^height (f i) ≤ M := Nat.pow_le_pow_right (by decide) he
      have hp : 1 ≤ 2^height (f i) := Nat.pow_pos (by decide)
      have b := Nat.mul_le_mul_right (y i) h
      have r := ih i
      unfold y w at *
      omega
    have combined (s : Finset (Fin (n+1))) :
        (∑ i ∈ s, units (a i)) ≤ (∑ i ∈ s, w i) + M*(∑ i ∈ s, y i) := by
      rw [mul_sum,← sum_add_distrib]
      exact sum_le_sum fun i _ => one i
    change (x+1)/2 + (∑ i, units (a i)) ≤ (∑ i, w i)+1+2^(m+1)*((x+∑ i,y i)/2)
    rw [pow_succ,Nat.mul_assoc]
    by_cases hx : 0 < x
    · have b := Nat.mul_le_mul_left M (show x-1+(∑ i,y i) ≤ 2*((x+∑ i,y i)/2) by omega)
      rw [Nat.mul_add] at b
      have p := Nat.le_mul_of_pos_left (x-1) pos
      have g := combined univ
      unfold M at *
      omega
    have zero : x = 0 := by omega
    simp only [zero,zero_add]
    by_cases ex : ∃ i, 0 < y i
    · obtain ⟨i,hi⟩ := ex
      have he : height (f i) ≤ m := le_sup (f := fun j => height (f j)) (mem_univ i)
      have h : 2^height (f i) ≤ M := Nat.pow_le_pow_right (by decide) he
      have saved : units (a i) ≤ w i + 1 + M * (y i-1) := by
        have r := ih i
        change _ ≤ _ + 1 + _ * y i at r
        have b := Nat.mul_le_mul_right (y i-1) h
        have eq : 2^height (f i)*(y i-1)+2^height (f i)=2^height (f i)*y i := by
          rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hi]
        unfold w
        omega
      rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ w (mem_univ i),
          ← add_sum_erase _ y (mem_univ i)]
      have b := Nat.mul_le_mul_left M
        (show y i-1+(∑ j ∈ univ.erase i,y j) ≤ 2*((y i+∑ j ∈ univ.erase i,y j)/2) by omega)
      rw [Nat.mul_add] at b
      have g := combined (univ.erase i)
      unfold M at *
      omega
    push Not at ex
    have z : (∑ i, y i) = 0 := sum_eq_zero fun i _ => by have := ex i; omega
    have g := combined univ
    rw [z,mul_zero] at g
    omega

theorem scalar_odd {T : Shape} (a : Load T) (large : waste T + 1 < units a) :
    2 ≤ greedy a := by
  have h := odd_scalar_bound a
  by_contra! small
  rw [Nat.div_eq_of_lt small,mul_zero] at h
  omega

end Pebbling.RootTree
#print axioms Pebbling.RootTree.scalar_odd
