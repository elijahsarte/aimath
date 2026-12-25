import OverfullConjecture.ToggleBalance

namespace ToggleAll

/-- A block has r entries q+1, the others q. -/
structure Block (n T : Int) where
  q : Int
  r : Int
  lo : 0 ≤ r
  hi : r < n
  sum : T = n*q+r

def balance (n T : Int) (h : 0 < n) : Block n T :=
  ⟨T/n, T%n, Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ h,
    by have := Int.emod_add_mul_ediv T n; omega⟩

variable {n T : Int}

def Pick (B : Block n T) (k s : Int) : Prop :=
  ∃ t, 0 ≤ t ∧ t ≤ B.r ∧ 0 ≤ k-t ∧ k-t ≤ n-B.r ∧ s = k*B.q+t

theorem floorBound (B : Block n T) (u : Int) (h : n*u ≤ T) : u ≤ B.q := by
  have := B.sum
  have := B.hi
  apply Classical.byContradiction
  intro hx
  have := Int.mul_le_mul_of_nonneg_left (show B.q+1 ≤ u by omega)
    (show 0 ≤ n by have := B.lo; omega)
  grind

theorem split {B : Block n T} {k s : Int} (p : Pick B k s) :
    0 ≤ k ∧ k ≤ n ∧ k*B.q ≤ s ∧ s ≤ ToggleBalance.high B.q B.r k ∧
    (n-k)*B.q ≤ T-s ∧ T-s ≤ (n-k)*(B.q+1) := by
  obtain ⟨t, h, i, j, l, e⟩ := p
  have := B.sum
  unfold ToggleBalance.high
  grind

def pureMin (C n : Int) := (C+1)*n-2*C
def outMin (C w b : Int) := (C+1)*b-min (2*C) (2*w*b)

local macro "collectTerms" : tactic =>
  `(tactic| (simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub,
    Int.one_mul, Int.mul_one, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc] at *; omega))

/-- The full lower row may force more than the two pure minima. -/
theorem mixed {C w b a d x y : Int}
    {A : Block w (pureMin C w)} {B : Block b (outMin C w b)}
    (hc : 0 ≤ C) (i : Pick A a x) (o : Pick B d y) :
    (a+d-2)*C+a+d-2*a*d ≤ x+y := by
  obtain ⟨ha, aw, lx, _, _, ux⟩ := split i
  obtain ⟨hd, db, ly, _, _, uy⟩ := split o
  have fb := floorBound B (C+1-2*w) (by unfold outMin; grind)
  have gy := Int.mul_le_mul_of_nonneg_left fb hd
  clear i o
  unfold pureMin at ux
  unfold outMin at uy
  by_cases h : C+1-2*d ≤ A.q
  · have := Int.mul_le_mul_of_nonneg_left h ha
    by_cases e : C+1 ≤ B.q
    · have := Int.mul_le_mul_of_nonneg_left e hd
      collectTerms
    · have := Int.mul_le_mul_of_nonneg_left (show B.q+1 ≤ C+1 by omega)
        (show 0 ≤ b-d by omega)
      collectTerms
  · have := Int.mul_le_mul_of_nonneg_left (show A.q+1 ≤ C+1-2*d by omega)
      (show 0 ≤ w-a by omega)
    collectTerms


def Budget {C w : Int} (A : Block w (pureMin C w)) (b J : Int) : Prop :=
  let M := pureMin C w + outMin C w b
  M ≤ 2*(w+b)+J-2 ∧ M ≤ J-(w-1)*C+w*w ∧
  ∀ a : Int, 0 ≤ a → a ≤ w →
    ToggleBalance.high A.q A.r a + pureMin C b ≤ J-(a-1)*C+a*a

variable {C w b J : Int}

theorem necessary (A : Block w (pureMin C w)) (X Y : Int)
    (hi : pureMin C w ≤ X) (ho : pureMin C b ≤ Y)
    (low : (w+b-2)*C+w+b-2*w*b ≤ X+Y)
    (gen : X+Y ≤ 2*(w+b)+J-2) (shore : X+Y ≤ J-(w-1)*C+w*w)
    (cuts : ∀ a : Int, 0 ≤ a → a ≤ w → ∃ xs ys : List Int,
      (xs.length : Int) = w-a ∧ (ys.length : Int) = a ∧
      (∀ x ∈ xs, ∀ y ∈ ys, x ≤ y) ∧ xs.sum + ys.sum = X ∧
      ys.sum + Y ≤ J-(a-1)*C+a*a) :
    Budget A b J := by
  have m : pureMin C w + outMin C w b ≤ X+Y := by
    unfold pureMin outMin at *
    collectTerms
  refine ⟨Int.le_trans m gen, Int.le_trans m shore, ?_⟩
  intro a ha aw
  obtain ⟨xs, ys, l, r, ord, eq, bound⟩ := cuts a ha aw
  have t := (ToggleBalance.compress xs ys A.q (X-w*A.q) ord
    (by rw [l, r]; grind)).2
  rw [r] at t
  have := A.sum
  unfold ToggleBalance.high at *
  omega

private theorem two (hc : 2 ≤ C) (hn : 4 ≤ n) : n*2 ≤ pureMin C n := by
  have := Int.mul_le_mul_of_nonneg_left hn (show 0 ≤ C-1 by omega)
  unfold pureMin
  collectTerms

theorem sufficient (hc : 2 ≤ C) (hw : 4 ≤ w) (hb : 4 ≤ b)
    {A : Block w (pureMin C w)} {B : Block b (outMin C w b)}
    (h : Budget A b J) {a d x y : Int} (i : Pick A a x) (o : Pick B d y) :
    (a+d-2)*C+a+d-2*a*d ≤ x+y ∧ x+y ≤ 2*(a+d)+J-2 ∧
    x+y ≤ J-(a-1)*C+a*a := by
  refine ⟨mixed (by omega) i o, ?_⟩
  obtain ⟨ha, aw, _, top, lx, _⟩ := split i
  obtain ⟨hd, db, _, _, ly, _⟩ := split o
  have fa := floorBound A 2 (two hc hw)
  have fb := floorBound B 2 (by
    have := two hc hb
    unfold outMin pureMin at *
    omega)
  have := Int.mul_le_mul_of_nonneg_left fa (show 0 ≤ w-a by omega)
  have := Int.mul_le_mul_of_nonneg_left fb (show 0 ≤ b-d by omega)
  obtain ⟨gen, full, cuts⟩ := h
  constructor
  · omega
  by_cases small : 2*C ≤ 2*w*b
  · have eq : outMin C w b = pureMin C b := by
      unfold outMin pureMin
      omega
    have := cuts a ha aw
    omega
  · have big := Int.mul_le_mul_of_nonneg_left hb (show 0 ≤ w by omega)
    rw [Int.mul_comm 2 w, Int.mul_assoc, Int.mul_comm 2 b, ← Int.mul_assoc] at small
    have large : w+a ≤ C := by omega
    have := Int.mul_le_mul_of_nonneg_left large (show 0 ≤ w-a by omega)
    collectTerms

end ToggleAll

#print axioms ToggleAll.necessary
#print axioms ToggleAll.sufficient
