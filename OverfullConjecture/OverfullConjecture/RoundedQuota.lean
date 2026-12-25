module
public import OverfullConjecture.Quota

@[expose] public section
namespace OverfullConjecture.Quota

variable {V : Type}

/-- A potential on the remaining vertices bounds the excess credit of
every continuation. The empty matching may stop at any state. -/
theorem potential_bound {E : V → V → Prop} {vs es} (h : Packing E vs es)
    (f g : V × V → Nat) (d : Nat) (P : List V → Nat)
    (step : ∀ ws rest x y, E x y → ws.Perm (x :: y :: rest) →
      f (x,y) + P rest ≤ d * g (x,y) + P ws) :
    total f es ≤ d * total g es + P vs := by
  induction h with
  | empty => simp [total]
  | take he perm _ ih =>
    have := step _ _ _ _ he perm
    simp only [total, List.map_cons, List.sum_cons, Nat.mul_add] at ih ⊢
    omega

/-- Exclude every packing falling even one unit short of the target.
Repeated sources allow independent integer weights. -/
theorem rounded_transfer {E : V → V → Prop} {vs es} (h : Packing E vs es)
    (rs : List (Row V)) (target : Row V) (d : Nat) (P : List V → Nat)
    (ok : ∀ r ∈ rs, r.demand ≤ total r.credit es)
    (step : ∀ ws rest x y, E x y → ws.Perm (x :: y :: rest) →
      load rs (x,y) + P rest ≤ d * target.credit (x,y) + P ws)
    (gap : d * (target.demand - 1) + P vs < (rs.map Row.demand).sum) :
    target.demand ≤ total target.credit es := by
  have := sources rs es ok
  have := potential_bound h (load rs) target.credit d P step
  by_cases enough : target.demand ≤ total target.credit es
  · exact enough
  have := Nat.mul_le_mul_left d (show total target.credit es ≤ target.demand - 1 by omega)
  omega

/-- Two unit quotas force a target hit when all unpaid edges share
one vertex and each needs only one extra unit. -/
theorem shared_vertex_transfer {E : V → V → Prop} {vs es} (h : Packing E vs es)
    (a b t : V × V → Nat) (p : V → Nat)
    (ha : 1 ≤ total a es) (hb : 1 ≤ total b es) (cost : (vs.map p).sum ≤ 1)
    (cover : ∀ x y, E x y → a (x,y) + b (x,y) ≤ 2 * t (x,y) + p x + p y) :
    1 ≤ total t es := by
  have paid := potential_bound h (fun e => a e + b e) t 2 (fun ws => (ws.map p).sum)
    (by
      intro ws rest x y he perm
      rw [(perm.map p).sum_nat]
      simp only [List.map_cons, List.sum_cons]
      have := cover x y he
      omega)
  have split : total (fun e => a e + b e) es = total a es + total b es := by
    clear paid h ha hb
    induction es with
    | nil => rfl
    | cons e es ih =>
      simp only [total, List.map_cons, List.sum_cons] at ih ⊢
      omega
  omega

end OverfullConjecture.Quota
