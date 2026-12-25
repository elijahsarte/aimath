module
public import OverfullConjecture.StarPooling

@[expose] public section
namespace OverfullConjecture.Quota.Star.CliquePlan

/-- Each group contributes its discarded numerator to a common reserve. -/
theorem batch_score {C : Nat → Nat} {u q : Nat} (hq : 0 < q)
    (H : ∀ j, C j = u*j/q) (xs : List Nat) :
    C xs.sum = (xs.map C).sum + (xs.map fun x => u*x%q).sum/q := by
  have account (ys : List Nat) :
      u*ys.sum = (ys.map fun x => u*x%q).sum + q*(ys.map C).sum := by
    induction ys with
    | nil => simp
    | cons x ys ih =>
      simp only [List.sum_cons, List.map_cons, Nat.mul_add, ih]
      have hx : u*x%q + q*C x = u*x := by rw [H, Nat.mod_add_div]
      omega
  rw [H, account, Nat.mul_comm q, Nat.add_mul_div_right _ _ hq, Nat.add_comm]

/-- Count extra points earned by attaching a fixed group at consecutive offsets. -/
def carryCount (C : Nat → Nat) (a t : Nat) : Nat → Nat
  | 0 => 0
  | j+1 => carryCount C a t j + (C (a+j+t) - (C (a+j) + C t))

/-- In every full period the number of profitable offsets is the residue,
even when the rate is unreduced. -/
theorem carry_window {C : Nat → Nat} {u q : Nat} (hq : 0 < q)
    (H : ∀ j, C j = u*j/q) (a t : Nat) :
    carryCount C a t q = u*t%q := by
  have add (i : Nat) : C i + C t ≤ C (i+t) := by
    rw [H, H, H, Nat.mul_add, Nat.le_div_iff_mul_le hq, Nat.add_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
  let F := fun i => (List.range i |>.map C).sum
  have step (i) : F (i+1) = F i + C i := by
    simp [F, List.range_succ]
  have total (j) : carryCount C a t j + j*C t + F (a+j) + F (a+t) =
      F (a+t+j) + F a := by
    induction j with
    | zero => simp [carryCount, Nat.add_comm]
    | succ j ih =>
      rw [carryCount, Nat.succ_mul, ← Nat.add_assoc a j, step,
        ← Nat.add_assoc (a+t) j, step, show a+t+j = a+j+t by omega] at *
      have := add (a+j)
      omega
  have shift (i) : C (i+q) = C i + u := by
    rw [H, H, Nat.mul_add, Nat.add_mul_div_right _ _ hq]
  have strip (i) : F (i+q) = F i + F q + i*u := by
    induction i with
    | zero => simp [F]
    | succ i ih =>
      rw [Nat.succ_add, step, ih, shift, step, Nat.succ_mul]
      omega
  have e := total q
  rw [strip, strip, Nat.add_mul a t, Nat.mul_comm t u] at e
  have rem : u*t%q + q*C t = u*t := by rw [H, Nat.mod_add_div]
  omega

/-- One rate simultaneously controls every partition and every shift. -/
theorem pooling_batches (k n m s : Nat) :
    let C := fun j => capacity k n (m*j) (s*j)
    ∃ u q : Nat, 0 < q ∧ q ≤ min (peak n (2^(k+1))) (2^(k+1)*2)+1 ∧
      (∀ xs : List Nat, C xs.sum = (xs.map C).sum + (xs.map fun x => u*x%q).sum/q) ∧
      ∀ a t, carryCount C a t q = u*t%q := by
  obtain ⟨u,q,h,b,H⟩ := pooling_bounded k n m s
  exact ⟨u,q,h,b,batch_score h H,carry_window h H⟩

end OverfullConjecture.Quota.Star.CliquePlan
