module
public import Init

@[expose] public section
namespace OverfullConjecture.Quota

variable {V : Type}

/-- Each step spends two occurrences in the available vertex list.
Start with a duplicate-free enumeration for an ordinary matching. -/
inductive Packing (E : V → V → Prop) : List V → List (V × V) → Prop
  | empty (vs) : Packing E vs []
  | take {vs rest x y es} : E x y → vs.Perm (x :: y :: rest) →
      Packing E rest es → Packing E vs ((x,y) :: es)

def total (f : V × V → Nat) (es : List (V × V)) := (es.map f).sum

/-- Vertex prices pay for all source credits beyond the target credit. -/
theorem charge {E : V → V → Prop} {vs es} (h : Packing E vs es)
    (f g : V × V → Nat) (p : V → Nat)
    (cover : ∀ x y, E x y → f (x,y) ≤ g (x,y) + p x + p y) :
    total f es ≤ total g es + (vs.map p).sum := by
  induction h with
  | empty => simp [total]
  | take he perm _ ih =>
    rw [(perm.map p).sum_nat]
    have := cover _ _ he
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    omega

structure Row (V : Type) where
  credit : V × V → Nat
  demand : Nat

def load (rs : List (Row V)) (e : V × V) := (rs.map fun r => r.credit e).sum

private theorem splitLoad (r : Row V) (rs : List (Row V)) (es : List (V × V)) :
    total (load (r :: rs)) es = total r.credit es + total (load rs) es := by
  induction es with
  | nil => simp [total]
  | cons e es ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    have : load (r :: rs) e = r.credit e + load rs e := by simp [load]
    omega

theorem sources (rs : List (Row V)) (es : List (V × V))
    (ok : ∀ r ∈ rs, r.demand ≤ total r.credit es) :
    (rs.map Row.demand).sum ≤ total (load rs) es := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    rw [splitLoad, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (ok r (by simp)) (ih fun s hs => ok s (by simp [hs]))

/-- Repeated rows implement integer multipliers. No disjointness of rows required. -/
theorem transfer {E : V → V → Prop} {vs es} (h : Packing E vs es)
    (rs : List (Row V)) (target : Row V) (p : V → Nat)
    (ok : ∀ r ∈ rs, r.demand ≤ total r.credit es)
    (cover : ∀ x y, E x y → load rs (x,y) ≤ target.credit (x,y) + p x + p y)
    (budget : target.demand + (vs.map p).sum ≤ (rs.map Row.demand).sum) :
    target.demand ≤ total target.credit es := by
  have := sources rs es ok
  have := charge h (load rs) target.credit p cover
  omega

/-- Specialize to internal edge counts after matching deletion. -/
theorem residual {E : V → V → Prop} {vs es} (h : Packing E vs es)
    (rs : List (Row V)) (inside : V × V → Nat) (p : V → Nat)
    (edges degree half : Nat)
    (ok : ∀ r ∈ rs, r.demand ≤ total r.credit es)
    (cover : ∀ x y, E x y → load rs (x,y) ≤ inside (x,y) + p x + p y)
    (budget : edges - degree * half + (vs.map p).sum ≤ (rs.map Row.demand).sum) :
    edges - total inside es ≤ degree * half := by
  have bound : edges - degree * half ≤ total inside es :=
    transfer h rs ⟨inside, edges - degree * half⟩ p ok cover budget
  omega

end OverfullConjecture.Quota
