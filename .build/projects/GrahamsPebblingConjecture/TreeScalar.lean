import TreeQuota
import PrismDemand

namespace Pebbling.RootTree
open Finset

inductive Shape where
  | tip
  | fork (n : ℕ) (child : Fin (n+1) → Shape)

def height : Shape → ℕ
  | .tip => 0
  | .fork _ f => univ.sup (fun i => height (f i)) + 1

/-- R minus one. -/
def waste : Shape → ℕ
  | .tip => 0
  | .fork _ f => ∑ i, (waste (f i) + 2 ^ height (f i))

/-- Total initial mass and greedy root yield. -/
inductive Profile : Shape → ℕ → ℕ → Prop where
  | tip (x : ℕ) : Profile .tip x x
  | fork {n : ℕ} {f : Fin (n+1) → Shape} (x : ℕ)
      {s y : Fin (n+1) → ℕ} (below : ∀ i, Profile (f i) (s i) (y i)) :
      Profile (.fork n f) (x + ∑ i, s i) (x + ∑ i, y i / 2)

theorem mass_bound {T : Shape} {s y : ℕ} (h : Profile T s y) :
    s ≤ waste T + 2^height T * y := by
  induction h with
  | tip x => simp [waste,height]
  | @fork n f x s y below ih =>
    let M := 2 ^ height (.fork n f)
    have step (i : Fin (n+1)) :
        s i ≤ waste (f i) + 2^height (f i) + M*(y i/2) := by
      have he : height (f i)+1 ≤ height (.fork n f) :=
        Nat.succ_le_succ (le_sup (f := fun j => height (f j)) (mem_univ i))
      have le : 2^height (f i)*2 ≤ M := by
        rw [← pow_succ]
        exact Nat.pow_le_pow_right (by decide) he
      have g := Nat.mul_le_mul_left (2^height (f i))
        (show y i ≤ 2*(y i/2)+1 by omega)
      rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc] at g
      have b := Nat.mul_le_mul_right (y i/2) le
      have := ih i
      omega
    have t := sum_le_sum (s := univ) fun i _ => step i
    rw [sum_add_distrib, ← mul_sum] at t
    have extra : x ≤ M*x := Nat.le_mul_of_pos_left _ (by unfold M; positivity)
    rw [waste,Nat.mul_add]
    unfold M at *
    omega

theorem attain (T : Shape) (z : ℕ) :
    Profile T (waste T + 2^height T * z) z := by
  induction T generalizing z with
  | tip => simpa [waste,height] using Profile.tip z
  | fork n f ih =>
    obtain ⟨j,_,hj⟩ := exists_mem_eq_sup (univ : Finset (Fin (n+1)))
      univ_nonempty (fun i => height (f i))
    let y := fun i => 1 + if i = j then 2*z else 0
    have mass : (∑ i, (waste (f i)+2^height (f i)*y i)) =
        waste (.fork n f)+2^height (.fork n f)*z := by
      simp only [y,Nat.mul_add,Nat.mul_one,← Nat.add_assoc]
      rw [sum_add_distrib,waste,height,hj,pow_succ,Nat.mul_assoc]
      simp [mul_ite]
    have out : (∑ i, y i / 2) = z := by
      rw [sum_eq_single j]
      · simp [y]; omega
      · intro i _ ne
        simp [y,ne]
      · simp
    have h := Profile.fork 0 (fun i => ih i (y i))
    rw [zero_add,zero_add,mass,out] at h
    exact h

theorem columns {T : Shape} {p : ℕ} {s y : Fin p → ℕ}
    (h : ∀ i, Profile T (s i) (y i)) :
    (∑ i, s i) ≤ p*waste T + 2^height T * ∑ i, y i := by
  have b := sum_le_sum (s := univ) fun i _ => mass_bound (h i)
  simpa only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul,← mul_sum] using b

theorem threshold (T : Shape) (k N : ℕ) :
    (∀ s y, Profile T s y → N ≤ s → k+1 ≤ y) ↔
    waste T + 2^height T * k < N := by
  constructor
  · intro h
    by_contra! le
    have := h _ _ (attain T k) le
    omega
  · intro h s y profile big
    by_contra! small
    have := mass_bound profile
    have := Nat.mul_le_mul_left (2^height T) (show y ≤ k by omega)
    omega

end Pebbling.RootTree
#print axioms Pebbling.RootTree.mass_bound
#print axioms Pebbling.RootTree.attain
#print axioms Pebbling.RootTree.columns
#print axioms Pebbling.RootTree.threshold
