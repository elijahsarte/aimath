import CrossRoute
namespace Pebbling
open SimpleGraph Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {t z : V}

structure CrossLayers (G : SimpleGraph V) [DecidableRel G.Adj] (t z : V) where
  A : Finset V
  B : Finset V
  split : ∀ f : V → ℕ, (∑ v,f v) = f t + f z + (∑ v ∈ A,f v) + ∑ v ∈ B,f v
  wide : 2 ≤ B.card
  near : ∀ a ∈ A, G.Adj a t
  far : ∀ b ∈ B, G.Adj z b
  two : ∀ b ∈ B, 2 ≤ (A.filter (G.Adj b)).card
  back : ∀ a ∈ A, ∃ b ∈ B, G.Adj b a

omit [Fintype V] in
theorem packets_at (S : Finset V) (D : Config V) (i : V) (k : ℕ) :
    packets (S.filter (fun v => D v = k)) k i =
      if i ∈ S ∧ D i = k then k else 0 := by
  simp [packets,pile]

omit [Fintype V] [DecidableEq V] in
theorem count_stock (S : Finset V) (D : Config V) (k : ℕ) :
    (∑ v ∈ S, if D v = k then k else 0) = k*(S.filter (fun v => D v = k)).card := by
  rw [← sum_filter,sum_const,smul_eq_mul,Nat.mul_comm]

omit [DecidableEq V] in
theorem CrossLayers.order (f : CrossLayers G t z) :
    Fintype.card V = 2+f.A.card+f.B.card := by
  simpa using f.split (fun _ => 1)

theorem CrossLayers.inventory (f : CrossLayers G t z) {C : Config V}
    (h : CrossResidual G t C) :
    let U := f.A.filter (fun v => C v = 1)
    let T := f.B.filter (fun v => C v = 3)
    let D := f.B.filter (fun v => C v = 2)
    let S := f.B.filter (fun v => C v = 1)
    (∑ v,C v) ≤ C z+U.card+3*T.card+2*D.card+S.card ∧
    pile z (C z)+packets U 1+packets T 3+packets D 2+packets S 1 ≤ C := by
  constructor
  · have left := sum_le_sum (s := f.A) (fun a ha =>
      show C a ≤ if C a = 1 then 1 else 0 by
        have := h.near (f.near a ha)
        split <;> omega)
    have right := sum_le_sum (s := f.B) (fun b hb =>
      show C b ≤ (if C b = 3 then 3 else 0)+(if C b = 2 then 2 else 0)+
          (if C b = 1 then 1 else 0) by
        obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (f.A.filter (G.Adj b)).card by
          have := f.two b hb; omega)
        have := h.far (mem_filter.mp ha).2 (f.near a (mem_filter.mp ha).1)
        split_ifs <;> omega)
    rw [count_stock] at left
    rw [sum_add_distrib,sum_add_distrib,count_stock,count_stock,count_stock] at right
    rw [f.split C,h.empty]
    omega
  intro x
  have eq := f.split (fun v => if x = v then 1 else 0)
  simp at eq
  simp only [Pi.add_apply,pile,packets_at]
  by_cases xz : x = z
  · subst x
    simp at eq
    have xa : z ∉ f.A := by intro a; simp [a] at eq; omega
    have xb : z ∉ f.B := by intro b; simp [b] at eq
    simp [xa,xb]
  simp only [xz,ite_false,zero_add]
  by_cases xa : x ∈ f.A
  · simp [xa] at eq
    have xb : x ∉ f.B := by intro b; simp [b] at eq
    simp [xa,xb]; split <;> omega
  simp only [xa,false_and,ite_false,zero_add]
  split_ifs <;> omega

end Pebbling
#print axioms Pebbling.CrossLayers.inventory
