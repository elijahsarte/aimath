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

end Hadamard.ModulePath
