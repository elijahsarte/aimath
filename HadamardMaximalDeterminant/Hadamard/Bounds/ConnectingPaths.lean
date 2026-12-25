import Init

namespace Hadamard.ConnectingPaths

-- Determinant, ones response, root response, mixed response, second minor.
structure State where
  a : Int
  b : Int
  r : Int
  x : Int
  z : Int

def Valid (p : State) : Prop := p.a*p.z = p.r*p.b-p.x^2

-- Omit the common factor 5^(m-1) from clique contrasts.
def step (m : Int) (p : State) : State :=
  ⟨(5+m)*p.a-m*p.r, (5+m)*p.b+m*(p.a-2*p.x-p.z),
   m*p.a, m*(p.a-p.x), m*p.b⟩

theorem border (m : Int) (p : State) (hp : Valid p) :
    p.a*(step m p).b = (step m p).a*p.b+m*(p.a-p.x)^2 := by
  unfold Valid at hp
  simp only [step]
  grind

theorem preserve (m : Int) (p : State) (hp : Valid p) : Valid (step m p) := by
  have h := border m p hp
  unfold Valid
  simp only [step] at h ⊢
  grind

theorem scale (k : Int) (p : State) (hp : Valid p) :
    Valid ⟨k*p.a, k*p.b, k*p.r, k*p.x, k*p.z⟩ := by
  unfold Valid at *
  dsimp
  grind

def det (p q : State) := p.a*q.a-p.r*q.r

def side (p q : State) := q.a*p.b-q.r*p.z

def response (p q : State) := side p q + side q p - 2*p.x*q.x

theorem diagonal (p q : State) (hp : Valid p) :
    p.a*side p q = det p q*p.b+q.r*p.x^2 := by
  unfold Valid at hp
  unfold side det
  grind

-- A cut through the path can move past any block in either direction.
theorem slide (m : Int) (p q : State) :
    det (step m p) q = det p (step m q) ∧
    response (step m p) q = response p (step m q) := by
  simp only [det, response, side, step]
  constructor <;> grind

def chain (p : State) (ms : List Int) := ms.foldl (fun s m => step m s) p

theorem cut (ms : List Int) (p q : State) :
    det (chain p ms) q = det p (chain q ms.reverse) ∧
    response (chain p ms) q = response p (chain q ms.reverse) := by
  induction ms generalizing p with
  | nil => exact ⟨rfl, rfl⟩
  | cons m ms ih =>
    obtain ⟨hd, hb⟩ := ih (step m p)
    simp only [chain, List.foldl_cons, List.reverse_cons, List.foldl_append,
      List.foldl_nil] at hd hb ⊢
    rw [hd, hb]
    exact slide m p _

end Hadamard.ConnectingPaths
