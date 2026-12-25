module
public import OverfullConjecture.Quota

@[expose] public section
namespace OverfullConjecture.Quota

variable {V : Type}

def internal (b : V → Bool) (e : V × V) : Nat :=
  if b e.1 && b e.2 then 1 else 0

def capacity (vs : List V) (b : V → Bool) :=
  (vs.map fun v => (b v).toNat).sum / 2

theorem internal_bound {E : V → V → Prop} {vs es} (h : Packing E vs es)
    (b : V → Bool) : total (internal b) es ≤ capacity vs b := by
  have bound := charge h (fun e => 2 * internal b e) (fun _ => 0)
    (fun v => (b v).toNat) (by
      intro x y _
      cases hx : b x <;> cases hy : b y <;> simp [internal, hx, hy])
  have twice : total (fun e => 2 * internal b e) es = 2 * total (internal b) es := by
    clear bound h
    induction es with
    | nil => simp [total]
    | cons e es ih =>
      simp only [total, List.map_cons, List.sum_cons] at ih ⊢
      omega
  rw [twice] at bound
  have zero : total (fun _ => 0) es = 0 := by
    clear bound twice h
    induction es with
    | nil => rfl
    | cons e es ih => simpa [total] using ih
  rw [zero] at bound
  unfold capacity
  omega

def bonus (bs : List (V → Bool)) (e : V × V) :=
  (bs.map fun b => internal b e).sum

private theorem add_bound {E : V → V → Prop} {vs es} (h : Packing E vs es)
    (g : V × V → Nat) (bs : List (V → Bool)) :
    total (fun e => g e + bonus bs e) es ≤ total g es + (bs.map (capacity vs)).sum := by
  induction bs with
  | nil => simp [bonus]
  | cons b bs ih =>
    have split : total (fun e => g e + bonus (b :: bs) e) es =
        total (fun e => g e + bonus bs e) es + total (internal b) es := by
      clear ih h
      induction es with
      | nil => simp [total]
      | cons e es step =>
        simp only [total, bonus, List.map_cons, List.sum_cons] at step ⊢
        omega
    rw [split, List.map_cons, List.sum_cons]
    have := internal_bound h b
    omega

/-- Repeating a set assigns it an integer price. Sets may overlap. -/
theorem blossom_transfer {E : V → V → Prop} {vs es} (h : Packing E vs es)
    (rs : List (Row V)) (target : Row V) (p : V → Nat) (bs : List (V → Bool))
    (ok : ∀ r ∈ rs, r.demand ≤ total r.credit es)
    (cover : ∀ x y, E x y →
      load rs (x,y) ≤ target.credit (x,y) + bonus bs (x,y) + p x + p y)
    (budget : target.demand + (vs.map p).sum + (bs.map (capacity vs)).sum ≤
      (rs.map Row.demand).sum) :
    target.demand ≤ total target.credit es := by
  have := sources rs es ok
  have := charge h (load rs) (fun e => target.credit e + bonus bs e) p cover
  have := add_bound h target.credit bs
  omega

/-- Three excess edges forming a triangle cannot be covered by one vertex unit. -/
theorem triangle_cost (x y z : Nat) (xy : 1 ≤ x + y) (yz : 1 ≤ y + z)
    (zx : 1 ≤ z + x) : 2 ≤ x + y + z := by
  omega

end OverfullConjecture.Quota
