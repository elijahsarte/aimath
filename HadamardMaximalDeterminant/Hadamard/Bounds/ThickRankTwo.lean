import Init

namespace Hadamard.ThickRankTwo

structure Leg where
  u : Int
  f : Int
  w : Int

structure State where
  d : Int
  A : Int
  M : Int
  W : Int
  E : Int

def extend (s : State) (i : Leg) : State :=
  ⟨i.u*s.d, i.u*s.A+i.f*s.d, i.u*s.M+i.f*i.w*s.d,
   i.u*s.W+i.f*i.w^2*s.d, i.u*s.E+i.f*(s.W-2*i.w*s.M+i.w^2*s.A)⟩

def run : List Leg → State
  | [] => ⟨1,0,0,0,0⟩
  | i :: rest => extend (run rest) i

theorem invariant (xs : List Leg) :
    let s := run xs
    s.d*s.E = s.A*s.W-s.M^2 := by
  induction xs with
  | nil => decide
  | cons i xs ih =>
    dsimp only at ih
    simp only [run, extend]
    grind

def plus (L H : Int) (s : State) := L*s.d+H*s.W
def score (a L H : Int) (s : State) := plus L H s-a*(L*s.A+H*s.E)

theorem score_identity (a L H : Int) (xs : List Leg) :
    let s := run xs
    s.d*score a L H s = (s.d-a*s.A)*plus L H s+a*H*s.M^2 := by
  have h := invariant xs
  dsimp only [score, plus] at *
  grind

-- Eliminate a tail of positive pivots before testing the exceptional leg.
def Good (xs : List Leg) := ∀ i ∈ xs, 0 < i.u ∧ 0 < i.f

private theorem square_nonneg (x : Int) : 0 ≤ x^2 := by
  rcases Int.le_total 0 x with h | h
  · have := Int.mul_nonneg h h
    grind
  · have := Int.mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -x by omega)
    grind

theorem positive_tail (L H : Int) (hl : 0 < L) (hh : 0 < H)
    (xs : List Leg) (hg : Good xs) :
    0 < (run xs).d ∧ 0 < plus L H (run xs) := by
  induction xs with
  | nil => simp [run, plus, hl]
  | cons i xs ih =>
    obtain ⟨hu,hf⟩ := hg i (by simp)
    obtain ⟨hd,hp⟩ := ih (fun j hj => hg j (by simp [hj]))
    refine ⟨Int.mul_pos hu hd, ?_⟩
    have h := Int.mul_pos hu hp
    have := Int.mul_nonneg (Int.le_of_lt (Int.mul_pos hh (Int.mul_pos hf hd))) (square_nonneg i.w)
    simp only [run, extend, plus] at *
    grind

-- The scaled pivot is also valid at u = 0.
theorem last_pivot (L H : Int) (i : Leg) (xs : List Leg) :
    0 < plus L H (run (i::xs)) ↔
      (-i.u)*plus L H (run xs) < H*i.f*i.w^2*(run xs).d := by
  simp only [run, extend, plus]
  grind

-- Two nonpositive diagonal entries obstruct the positive update.
-- Evaluate on (v,-w), perpendicular to (w,v), clearing denominators.
theorem obstruction (u t f g w v L H : Int)
    (hu : u ≤ 0) (ht : t ≤ 0) (hf : 0 < f) (hg : 0 < g) (hl : 0 < L) :
    L*(u*g*v^2+t*f*(-w)^2)+H*f*g*(w*v+v*(-w))^2 ≤ 0 := by
  have h₁ := Int.mul_nonpos_of_nonpos_of_nonneg hu
    (Int.mul_nonneg (Int.le_of_lt hg) (square_nonneg v))
  have h₂ := Int.mul_nonpos_of_nonpos_of_nonneg ht
    (Int.mul_nonneg (Int.le_of_lt hf) (square_nonneg (-w)))
  have := Int.mul_nonpos_of_nonpos_of_nonneg (Int.add_nonpos h₁ h₂) (Int.le_of_lt hl)
  grind

theorem uniform (w : Int) (xs : List Leg) (hw : ∀ i ∈ xs, i.w = w) :
    let s := run xs
    s.M = w*s.A ∧ s.W = w^2*s.A ∧ s.E = 0 := by
  induction xs with
  | nil => simp [run]
  | cons i xs ih =>
    have hi := hw i (by simp)
    have ht := ih (fun j hj => hw j (by simp [hj]))
    dsimp only at ht
    simp only [run, extend]
    grind

theorem uniform_score (a L H w : Int) (xs : List Leg)
    (hw : ∀ i ∈ xs, i.w = w) :
    score a L H (run xs) = L*(run xs).d-(a*L-H*w^2)*(run xs).A := by
  obtain ⟨_, hW, hE⟩ := uniform w xs hw
  unfold score plus
  rw [hW, hE]
  grind

-- Keep L fixed at the final body size, even on partial states.
theorem ratio_gap (a L H : Int) (i : Leg) (xs : List Leg) :
    let s := run xs
    let t := extend s i
    score a L H s * plus L H t - score a L H t * plus L H s =
      a*i.f*(plus L H s-H*i.w*s.M)^2 := by
  have h := invariant xs
  dsimp only at h
  have aux := congrArg (fun z => a*i.f*H^2*i.w^2*z) h
  dsimp only [score, plus, extend]
  grind

theorem prefix_positive (a L H : Int) (i : Leg) (xs : List Leg)
    (ha : 0 < a) (hf : 0 < i.f)
    (hs : 0 < plus L H (run xs))
    (ht : 0 < plus L H (run (i::xs)))
    (hv : 0 < score a L H (run (i::xs))) :
    0 < score a L H (run xs) := by
  have h := ratio_gap a L H i xs
  have hn := Int.mul_nonneg (Int.le_of_lt (Int.mul_pos ha hf))
    (square_nonneg (plus L H (run xs)-H*i.w*(run xs).M))
  apply Classical.byContradiction
  intro he
  have h₁ := Int.mul_nonpos_of_nonpos_of_nonneg (Int.not_lt.mp he) (Int.le_of_lt ht)
  have h₂ := Int.mul_pos hv hs
  simp only [run] at h₁ h₂
  dsimp only at h
  omega

end Hadamard.ThickRankTwo
