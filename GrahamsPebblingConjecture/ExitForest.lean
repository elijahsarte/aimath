import Init

namespace Pebbling.ExitForest

/-- A component after all non-tree pairs have been assigned.
Peel a leaf of stock x whose parent has stock y. The remaining
leaf order is fixed, with the parent anywhere in that order. -/
inductive Route : List Nat → Nat → Prop
  | single (x : Nat) : Route [x] (x/2)
  | leaf (x y : Nat) (a b : List Nat) (i j u : Nat)
      (split : i+j = 1) (next : Route (a ++ (y+j)::b) u) :
      Route (x :: (a ++ y::b)) ((x+i)/2 + u)

def stock (xs : List Nat) := xs.sum + (xs.length - 1)

theorem Route.upper {xs u} (r : Route xs u) : u ≤ stock xs / 2 := by
  induction r with
  | single => simp [stock]
  | leaf x y a b i j u split next ih =>
    simp only [stock,List.sum_cons,List.sum_append,List.length_cons,List.length_append] at *
    omega

/-- For a prescribed tree, choose the next leaf and parent externally. -/
theorem peel (x y : Nat) (a b : List Nat)
    (tail : ∀ j : Nat, j ≤ 1 →
      Route (a ++ (y+j)::b) (stock (a ++ (y+j)::b)/2)) :
    Route (x :: (a ++ y::b)) (stock (x :: (a ++ y::b))/2) := by
  let j := 1 - x%2
  have eq : stock (x :: (a ++ y::b))/2 =
      (x+x%2)/2 + stock (a ++ (y+j)::b)/2 := by
    simp only [stock,List.sum_cons,List.sum_append,List.length_append,List.length_cons,j]
    omega
  rw [eq]
  exact .leaf x y a b _ j _ (by unfold j; omega) (tail j (by unfold j; omega))

/-- Any parent selection rule works, including a fixed tree indexed
by the number of remaining vertices. -/
structure Parent (xs : List Nat) where
  left : List Nat
  value : Nat
  right : List Nat
  focus : xs = left ++ value::right

theorem optimal (pick : (xs : List Nat) → xs ≠ [] → Parent xs)
    (n : Nat) (xs : List Nat) (len : xs.length = n) (ne : xs ≠ []) :
    Route xs (stock xs / 2) := by
  induction n generalizing xs with
  | zero => simp_all
  | succ n ih =>
    cases xs with
    | nil => contradiction
    | cons x rest =>
      by_cases h : rest = []
      · subst rest
        simpa [stock] using Route.single x
      obtain ⟨a,y,b,e⟩ := pick rest h
      subst rest
      apply peel
      intro j _
      apply ih
      · simpa using len
      · simp

/-- Each block records initial middle piles and incoming far pairs.
Singletons are isolated. Larger blocks reserve a spanning tree. -/
structure Block where
  mid : List Nat
  pairs : Nat
  base : List Nat
  nonempty : base ≠ []
  size : base.length = mid.length
  balance : stock base = mid.sum + pairs
  isolated : mid.length = 1 → pairs = 0

def Block.out (c : Block) := stock c.base / 2

theorem Block.cost (c : Block) :
    c.mid.sum + 2*c.pairs ≤ c.mid.length + 4*c.out := by
  have h := c.balance
  have s := c.size
  have n : 0 < c.base.length := List.length_pos_iff.mpr c.nonempty
  have i := c.isolated
  unfold Block.out
  omega

def delivered (cs : List Block) := (cs.map Block.out).sum

theorem quota (cs : List Block) (farMass farCount t k : Nat)
    (pairs : farMass ≤ farCount + 2*(cs.map Block.pairs).sum)
    (large : farCount + (cs.map (fun c => c.mid.length)).sum + 1 + 4*k ≤
      t + farMass + (cs.map (fun c => c.mid.sum)).sum) :
    k+1 ≤ t + delivered cs := by
  have h : (cs.map (fun c => c.mid.sum)).sum + 2*(cs.map Block.pairs).sum ≤
      (cs.map (fun c => c.mid.length)).sum + 4*delivered cs := by
    clear pairs large
    induction cs with
    | nil => simp [delivered]
    | cons c cs ih =>
      simp only [delivered,List.map_cons,List.sum_cons] at *
      have := c.cost
      omega
  omega

def charge (xs : List Nat) := (xs.map (fun x => (x+1)/2)).sum

theorem charge_le (xs : List Nat) : charge xs ≤ xs.sum := by
  induction xs with
  | nil => simp [charge]
  | cons x xs ih =>
    simp only [charge,List.map_cons,List.sum_cons] at *
    omega

theorem Block.saving (c : Block) :
    charge c.mid + c.pairs + min 1 c.out ≤ c.mid.length + 2*c.out := by
  have h := c.balance
  have s := c.size
  have n : 0 < c.base.length := List.length_pos_iff.mpr c.nonempty
  have i := c.isolated
  have m := charge_le c.mid
  unfold Block.out
  by_cases one : c.mid.length = 1
  · obtain ⟨x,e⟩ := List.length_eq_one_iff.mp one
    simp [e,charge] at *
    omega
  omega

theorem donor (cs : List Block) (farCharge farCount t : Nat)
    (pairs : farCharge ≤ farCount + (cs.map Block.pairs).sum) :
    (t+1)/2 + farCharge + (cs.map (fun c => charge c.mid)).sum ≤
      farCount + (cs.map (fun c => c.mid.length)).sum + 1 +
        4*((t + delivered cs)/2) := by
  have h : (cs.map (fun c => charge c.mid)).sum + (cs.map Block.pairs).sum +
      min 1 (delivered cs) ≤
      (cs.map (fun c => c.mid.length)).sum + 2*delivered cs := by
    clear pairs
    induction cs with
    | nil => simp [delivered]
    | cons c cs ih =>
      have s := c.saving
      simp only [delivered,List.map_cons,List.sum_cons] at *
      omega
  omega

end Pebbling.ExitForest
