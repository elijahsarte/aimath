import StarQuota

namespace Pebbling.Layer

/-- Either stop at the distance term or pay for one more wide row. -/
def scanCost : List Nat → Nat → Nat
  | [], q => 2*q
  | w :: ws, q => max (2^(ws.length+2)*q) (w + scanCost ws q)

theorem distance_le_scan (ws : List Nat) (q : Nat) :
    2^(ws.length+1)*q ≤ scanCost ws q := by
  cases ws with
  | nil => simp [scanCost]
  | cons => exact Nat.le_max_left _ _

theorem sorted_cost (ws : List Nat) (desc : ws.Pairwise (· ≥ ·)) (k : Nat) :
    extremal ws k + 1 = scanCost ws (k+1) := by
  cases ws with
  | nil => simp [extremal, scanCost]; omega
  | cons w ws =>
    obtain ⟨top, tail⟩ := List.pairwise_cons.mp desc
    have a := sorted_cost ws tail k
    have b := sorted_cost ws tail (2*k+1)
    have d := distance_le_scan ws (2*k+1+1)
    have power (n : Nat) : 2^n*(2*k+1+1) = 2^(n+1)*(k+1) := by
      rw [Nat.pow_succ, Nat.mul_assoc, show 2*k+1+1 = 2*(k+1) by omega]
    rw [power] at d
    rw [extremal, scanCost]
    cases ws with
    | nil => simp only [scanCost, List.length_nil] at *; omega
    | cons v vs =>
      have h : w ≥ v := top v (by simp)
      have e := (List.pairwise_cons.mp tail).2
      have c := sorted_cost vs e (2*k+1)
      rw [scanCost] at b
      simp only [List.length_cons] at *
      rw [power] at b
      change extremal (v :: vs) (2*k+1) + 1 =
        max (2^(vs.length+1+2)*(k+1)) _ at b
      rw [← a]
      have bound : extremal vs (2*k+1) ≤ extremal (v :: vs) k := by
        rw [extremal]; exact Nat.le_max_right _ _
      clear a d
      omega
termination_by ws.length

theorem scan_le (ws : List Nat) (q budget : Nat) :
    scanCost ws q ≤ budget ↔ ∀ xs ys : List Nat, ws = xs ++ ys →
      xs.sum + 2^(ys.length+1)*q ≤ budget := by
  induction ws generalizing budget with
  | nil =>
    constructor
    · intro h xs ys eq
      simp at eq
      obtain ⟨rfl,rfl⟩ := eq
      simpa [scanCost] using h
    · intro h
      simpa [scanCost] using h [] [] rfl
  | cons w ws ih =>
    rw [scanCost]
    constructor
    · intro h xs ys eq
      cases xs with
      | nil =>
        simp at eq
        subst ys
        simp only [List.sum_nil, Nat.zero_add, List.length_cons]
        exact Nat.le_trans (Nat.le_max_left _ _) h
      | cons v vs =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj eq
        have t := (ih (budget-w)).mp (by omega) vs ys rfl
        rw [List.sum_cons]
        omega
    · intro h
      have d := h [] (w :: ws) rfl
      simp only [List.sum_nil, Nat.zero_add, List.length_cons] at d
      have top := h [w] ws rfl
      simp only [List.sum_cons, List.sum_nil] at top
      have t : scanCost ws q ≤ budget-w := by
        apply (ih _).mpr
        intro xs ys eq
        have u := h (w::xs) ys (by simp [eq])
        rw [List.sum_cons] at u
        omega
      exact Nat.max_le.mpr ⟨d, by omega⟩

def Fits (ws : List Nat) (q : Nat) : Prop :=
  ∀ xs ys : List Nat, ws = xs ++ ys →
    xs.sum + 2^(ys.length+1)*q ≤ 2^(ws.length+1)*q

theorem distance_iff {ws sorted : List Nat} (p : ws.Perm sorted)
    (desc : sorted.Pairwise (· ≥ ·)) (k : Nat) :
    extremal ws k + 1 = 2^(ws.length+1)*(k+1) ↔ Fits sorted (k+1) := by
  rw [extremal_perm p, sorted_cost sorted desc, p.length_eq, Fits, ← scan_le]
  exact ⟨fun h => Nat.le_of_eq h, fun h => Nat.le_antisymm h (distance_le_scan _ _)⟩

theorem distance_two {ws sorted : List Nat} (p : ws.Perm sorted)
    (desc : sorted.Pairwise (· ≥ ·)) (k : Nat) (fit : Fits sorted (k+1))
    (a : Fiber ws 0) (b : List Nat) (shape : b.length = a.flat.length)
    (large : 2^(ws.length+2)*(k+1) ≤ a.mass + b.sum) :
    StarWin a [b] (k+1) := by
  apply star_quota a [b] k (by simpa using shape)
  rw [(distance_iff p desc k).mpr fit, List.length_singleton]
  rw [Nat.pow_succ 2 (ws.length+1), Nat.mul_comm _ 2, Nat.mul_assoc] at large
  simpa [Clique.mass] using large

end Pebbling.Layer

