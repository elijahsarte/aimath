import Obstruction

namespace Pebbling.Token.Graph.Obstruction

/-- Vertices in S may hold one uncharged pebble. -/
def discounted (w : Nat → Nat) (S : List Nat) : Weight := fun x n =>
  w x * (n - if x ∈ S then 1 else 0)

theorem discountedCost {w : Nat → Nat} {S : List Nat} {x y : Nat}
    (edge : w y ≤ w x * (if x ∈ S then 1 else 2)) (i j : Nat) :
    discounted w S x i + discounted w S y (j+1) ≤
    discounted w S x (i+2) + discounted w S y j := by
  have gain : discounted w S y (j+1) ≤ discounted w S y j + w y := by
    unfold discounted
    rw [← Nat.mul_succ]
    apply Nat.mul_le_mul_left
    omega
  have loss : discounted w S x i + w y ≤ discounted w S x (i+2) := by
    apply Nat.le_trans (Nat.add_le_add_left edge _)
    unfold discounted
    rw [← Nat.mul_add]
    apply Nat.mul_le_mul_left
    split <;> omega
  omega

private theorem uniform (L : List Nat) (f : Nat → Nat) (n : Nat)
    (h : ∀ i ∈ L, f i = n) : (L.map f).sum = L.length*n := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.map_cons,List.sum_cons,h i (by simp),ih (by grind),List.length_cons,
      Nat.succ_mul,Nat.add_comm]

/-- Stack one short of the target cost and retain every discounted singleton. -/
theorem stack {adj : Nat → Nat → Prop} {r c : Nat} {S D : List Nat}
    (u : (r::c::(S ++ D)).Nodup)
    (closed : ∀ x y, adj x y → x ∈ r::c::(S ++ D) ∧ y ∈ r::c::(S ++ D))
    (w : Nat → Nat) (base : w c = 1)
    (edges : ∀ x y, adj x y → w y ≤ w x * (if x ∈ S then 1 else 2))
    (q : Nat) (pos : 0 < w r * q) :
    ∃ a : Board, a r = 0 ∧ (∀ i, i ∉ r::c::(S ++ D) → a i = 0) ∧
      total (r::c::(S ++ D)) (fun _ n => n) a + 1 = w r * q + S.length ∧
      ∀ b, Reach adj a b → b r < q := by
  have facts := u
  simp [List.nodup_cons,List.nodup_append] at facts
  have rc : r ≠ c := by grind
  have rs : r ∉ S := by grind
  have cs : c ∉ S := by grind
  let a : Board := fun i => if i = c then w r * q - 1 else if i ∈ S then 1 else 0
  have ar : a r = 0 := by simp [a,rc,rs]
  have ac : a c = w r * q - 1 := by simp [a]
  have one : ∀ i ∈ S, a i = 1 := by intro i hi; simp [a,hi,show i ≠ c by grind]
  have zero : ∀ i ∈ D, a i = 0 := by intro i hi; simp [a]; grind
  refine ⟨a,ar,by intro i hi; simp [a]; grind,?_,?_⟩
  · simp only [total,List.map_cons,List.sum_cons,List.map_append,List.sum_append,
      ar,ac,uniform S a 1 one,uniform D a 0 zero,Nat.mul_one,Nat.mul_zero]
    omega
  · intro b p
    have z := monotone u closed (discounted w S)
      (fun x y h => discountedCost (edges x y h)) p
    have free := uniform (S ++ D) (fun i => discounted w S i (a i)) 0 (by
      intro i hi
      rcases List.mem_append.mp hi with s|d
      · simp [discounted,s,one i s]
      · simp [discounted,zero i d])
    simp only [total,List.map_cons,List.sum_cons,ar,ac,free,Nat.mul_zero] at z
    simp [discounted,rs,cs,base] at z
    apply Nat.lt_of_not_ge
    intro h
    have := Nat.mul_le_mul_left (w r) h
    omega

/-- The exponent counts departures from vertices without a singleton. -/
inductive Walk (adj : Nat → Nat → Prop) (S : List Nat) : Nat → Nat → Nat → Prop
  | start (x) : Walk adj S x x 0
  | step {x y z d} : Walk adj S x y d → adj y z →
      Walk adj S x z (d + if y ∈ S then 0 else 1)

theorem walkBound {adj : Nat → Nat → Prop} {S : List Nat} {c r d : Nat}
    (w : Nat → Nat) (base : w c = 1)
    (edges : ∀ x y, adj x y → w y ≤ w x * (if x ∈ S then 1 else 2))
    (p : Walk adj S c r d) : w r ≤ 2^d := by
  induction p with
  | start => simp [base]
  | @step y z d _ e ih =>
    apply Nat.le_trans (edges y z e)
    rw [Nat.pow_add]
    apply Nat.mul_le_mul ih
    split <;> simp

theorem levelCost {S : List Nat} (level : Nat → Nat) (x y : Nat)
    (h : level y ≤ level x + if x ∈ S then 0 else 1) :
    2 ^ level y ≤ 2 ^ level x * (if x ∈ S then 1 else 2) := by
  apply Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) h)
  rw [Nat.pow_add]
  split <;> simp

end Pebbling.Token.Graph.Obstruction
