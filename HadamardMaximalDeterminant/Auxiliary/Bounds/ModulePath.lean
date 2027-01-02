import Init

namespace Hadamard.ModulePath

structure Block where
  a : Int
  b : Int

structure State where
  d : Int
  e : Int
  r : Int
  t : Int
  w : Int

def empty : State := ⟨1, 0, 0, 0, 0⟩

def extend (p : State) (m : Block) : State :=
  ⟨p.d*m.a-p.r*m.b, p.e*m.a+(p.d-2*p.t-p.w)*m.b,
   p.d*m.b, (p.d-p.t)*m.b, p.e*m.b⟩

def Valid (p : State) := p.d*p.w = p.e*p.r-p.t^2

theorem border (p : State) (m : Block) (hp : Valid p) :
    p.d*(extend p m).e = (extend p m).d*p.e + m.b*(p.d-p.t)^2 := by
  unfold Valid at hp
  simp only [extend]
  grind

theorem preserve (p : State) (m : Block) (hp : Valid p) :
    Valid (extend p m) := by
  have h := border p m hp
  unfold Valid
  simp only [extend] at h ⊢
  grind

def run (p : State) (ms : List Block) := ms.foldl extend p

theorem valid_run (ms : List Block) (p : State) (hp : Valid p) :
    Valid (run p ms) := by
  induction ms generalizing p with
  | nil => exact hp
  | cons m ms ih => exact ih _ (preserve p m hp)

def join (p q : State) : Int × Int :=
  (p.d*q.d-p.r*q.r, p.e*q.d+p.d*q.e-p.w*q.r-p.r*q.w-2*p.t*q.t)

theorem slide (p q : State) (m : Block) :
    join (extend p m) q = join p (extend q m) := by
  simp only [join, extend, Prod.mk.injEq]
  constructor <;> grind

theorem shift (ms : List Block) (p q : State) :
    join (run p ms) q = join p (run q ms.reverse) := by
  induction ms generalizing p with
  | nil => rfl
  | cons m ms ih =>
    simp only [run, List.foldl_cons, List.reverse_cons, List.foldl_append,
      List.foldl_nil] at ih ⊢
    rw [ih, slide]

-- The two separately evaluated halves give the sequential result.
theorem split (left right : List Block) :
    let s := run empty (left ++ right)
    (s.d, s.e) = join (run empty left) (run empty right.reverse) := by
  have h := shift right (run empty left) empty
  simp only [run, List.foldl_append, join, empty, Int.mul_one, Int.mul_zero,
    Int.sub_zero, Int.add_zero] at h ⊢
  exact h

-- Closed form used to cache every admissible oriented half of P6.
theorem triple (a b c x y z : Int) :
    let d := a*b-x*y
    let e := a*y+b*x-2*x*y
    run empty [⟨a,x⟩, ⟨b,y⟩, ⟨c,z⟩] =
      ⟨d*c-a*y*z, e*c+(d-2*(a-x)*y-x*y)*z,
       d*z, (d-(a-x)*y)*z, e*z⟩ := by
  simp only [run, empty, List.foldl_cons, List.foldl_nil, extend, State.mk.injEq]
  grind

-- Every nonempty prefix must have positive determinant.
def Feasible (p : State) : List Block → Prop
  | [] => True
  | m :: ms => 0 < (extend p m).d ∧ Feasible (extend p m) ms

theorem feasible_append (xs ys : List Block) (p : State) :
    Feasible p (xs ++ ys) ↔ Feasible p xs ∧ Feasible (run p xs) ys := by
  induction xs generalizing p with
  | nil => simp [Feasible, run]
  | cons m xs ih =>
    simp only [List.cons_append, Feasible, ih, and_assoc]
    rfl

-- The total response cannot decrease under a feasible extension.
theorem response_step (p : State) (m : Block) (hp : Valid p) (hb : 0 ≤ m.b) :
    (extend p m).d*p.e ≤ p.d*(extend p m).e := by
  rw [border p m hp]
  have h := Int.mul_nonneg hb (Int.sq_nonneg (p.d-p.t))
  omega

theorem final_pos (ms : List Block) (p : State) (hd : 0 < p.d)
    (hf : Feasible p ms) : 0 < (run p ms).d := by
  induction ms generalizing p with
  | nil => exact hd
  | cons m ms ih => exact ih (extend p m) hf.1 hf.2

theorem response_run (ms : List Block) (p : State) (hp : Valid p)
    (hd : 0 < p.d) (hb : ∀ m ∈ ms, 0 ≤ m.b) (hf : Feasible p ms) :
    (run p ms).d*p.e ≤ p.d*(run p ms).e := by
  induction ms generalizing p with
  | nil => exact Int.le_refl _
  | cons m ms ih =>
    obtain ⟨hm, hs⟩ := hf
    have h := ih (extend p m) (preserve p m hp) hm
      (fun x hx => hb x (List.mem_cons_of_mem _ hx)) hs
    have hpos : 0 < (run (extend p m) ms).d := by
      exact final_pos ms _ hm hs
    have h₁ := Int.mul_le_mul_of_nonneg_left
      (response_step p m hp (hb m (by simp))) (Int.le_of_lt hpos)
    have h₂ := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt hd)
    change (run (extend p m) ms).d*p.e ≤ p.d*(run (extend p m) ms).e
    apply Int.le_of_mul_le_mul_left _ hm
    grind

-- A chord certificate transfers every integral linear score cap.
theorem chord_cap (u v x y d e A B cap : Int)
    (hl : u ≤ d) (hr : d ≤ x) (hw : u < x) (hb : 0 ≤ B)
    (hc : (x-d)*v+(d-u)*y ≤ (x-u)*e)
    (hu : A*u-B*v ≤ cap) (hx : A*x-B*y ≤ cap) :
    A*d-B*e ≤ cap := by
  have h₁ := Int.mul_le_mul_of_nonneg_left hu (Int.sub_nonneg.mpr hr)
  have h₂ := Int.mul_le_mul_of_nonneg_left hx (Int.sub_nonneg.mpr hl)
  have h₃ := Int.mul_le_mul_of_nonneg_left hc hb
  apply Int.le_of_mul_le_mul_left _ (show 0 < x-u by omega)
  grind

theorem ray_cap (x y d e A B cap : Int)
    (hd : 0 < d) (hr : d ≤ x) (hb : 0 ≤ B) (hp : 0 ≤ cap)
    (hc : d*y ≤ x*e) (hx : A*x-B*y ≤ cap) :
    A*d-B*e ≤ cap := by
  have h₁ := Int.mul_le_mul_of_nonneg_left hx (Int.le_of_lt hd)
  have h₂ := Int.mul_le_mul_of_nonneg_left hc hb
  have h₃ := Int.mul_le_mul_of_nonneg_right hr hp
  apply Int.le_of_mul_le_mul_left _ (show 0 < x by omega)
  grind

-- K4, fifteen singletons, K4. Each K4 has determinant 9*5^3.
def peak : List Block :=
  [⟨1125,500⟩] ++ List.replicate 15 ⟨6,1⟩ ++ [⟨1125,500⟩]

theorem peak_score :
    let s := run empty peak
    s.d = 338576299074375000 ∧ s.e = 884589458046250000 ∧
    4*s.d-s.e = 469715738251250000 := by
  decide +kernel

-- The first/last mixed adjugate entry starts at b and changes by -b
-- when a new block is appended.
def mixed (ms : List Block) : Int :=
  ms.foldl (fun c m => c * (-m.b)) (-1)

theorem mixed_append (ms : List Block) (m : Block) :
    mixed (ms ++ [m]) = -mixed ms * m.b := by
  simp only [mixed, List.foldl_append, List.foldl_cons, List.foldl_nil]
  grind

theorem mixed_reverse (ms : List Block) : mixed ms.reverse = mixed ms := by
  have aux (xs : List Block) (z : Int) :
      xs.foldl (fun c m => c * (-m.b)) z = -z * mixed xs := by
    induction xs generalizing z with
    | nil => simp [mixed]
    | cons m xs ih =>
      unfold mixed
      simp only [List.foldl_cons, ih]
      grind
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rw [List.reverse_cons, mixed_append, ih]
    conv => rhs; unfold mixed; rw [List.foldl_cons, aux]
    grind

theorem reverse_pair (ms : List Block) :
    (run empty ms.reverse).d = (run empty ms).d ∧
    (run empty ms.reverse).e = (run empty ms).e := by
  have h := shift ms empty empty
  simp only [join, empty, Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul,
    Int.sub_zero, Int.zero_add, Int.add_zero, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

-- Store d times the closed response numerator to avoid division.
def closePair (p q : State) (c : Int) (m : Block) : Int × Int :=
  let h := p.d*m.a-(p.r+q.r+2*c)*m.b
  (h, h*p.e + m.b*(p.d-(p.t+q.t))^2)

def ring (ms : List Block) (m : Block) :=
  closePair (run empty ms) (run empty ms.reverse) (mixed ms) m

theorem ring_reverse (ms : List Block) (m : Block) :
    ring ms.reverse m = ring ms m := by
  unfold ring
  rw [List.reverse_reverse, mixed_reverse]
  obtain ⟨hd, he⟩ := reverse_pair ms
  simp only [closePair, hd, he, Prod.mk.injEq]
  constructor <;> grind

theorem ring_border (p q : State) (c w : Int) (m : Block)
    (hw : p.d*w = p.e*(p.r+q.r+2*c)-(p.t+q.t)^2) :
    let s := extend ⟨p.d,p.e,p.r+q.r+2*c,p.t+q.t,w⟩ m
    closePair p q c m = (s.d, p.d*s.e) := by
  have h := border ⟨p.d,p.e,p.r+q.r+2*c,p.t+q.t,w⟩ m hw
  exact Prod.ext rfl h.symm

-- Cut at one of the three K2 children of the maximizing C20.
def ringPeakPath : List Block :=
  let gap := List.replicate 2 (Block.mk 6 1)
  gap ++ [⟨35,10⟩] ++ gap ++ [⟨35,10⟩] ++ List.replicate 13 ⟨6,1⟩

theorem ring_peak_score :
    let p := run empty ringPeakPath
    let z := ring ringPeakPath ⟨35,10⟩
    0 < p.d ∧ 0 < z.1 ∧ 4*z.1*p.d-z.2 = 459217440903708625*p.d := by
  decide +kernel

end Hadamard.ModulePath
