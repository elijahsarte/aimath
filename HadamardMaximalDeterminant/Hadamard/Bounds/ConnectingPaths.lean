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

-- Disjoint union, using the sum of the root indicators as the new probe.
namespace Hadamard.ConnectingPaths

def merge (p q : State) : State :=
  ⟨p.a*q.a, p.b*q.a+p.a*q.b, p.r*q.a+p.a*q.r, p.x*q.a+p.a*q.x,
   p.z*q.a+p.a*q.z+p.r*q.b+p.b*q.r-2*p.x*q.x⟩

theorem merge_valid (p q : State) (hp : Valid p) (hq : Valid q) :
    Valid (merge p q) := by
  unfold Valid at *
  simp only [merge]
  grind

theorem merge_comm (p q : State) : merge p q = merge q p := by
  unfold merge
  congr 1 <;> grind

theorem merge_assoc (p q r : State) :
    merge (merge p q) r = merge p (merge q r) := by
  simp only [merge]
  congr 1 <;> grind

def bundle : List State → State
  | [] => ⟨1, 0, 0, 0, 0⟩
  | p :: ps => merge p (bundle ps)

theorem bundle_perm {ps qs : List State} (h : ps.Perm qs) :
    bundle ps = bundle qs := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [bundle, ih]
  | swap p q ps => simp only [bundle, ← merge_assoc, merge_comm q p]
  | trans _ _ ih jh => exact ih.trans jh

theorem hub_valid (m : Int) (ps : List State) (h : ∀ p ∈ ps, Valid p) :
    Valid (step m (bundle ps)) := by
  apply preserve
  induction ps with
  | nil => simp [Valid, bundle]
  | cons p ps ih =>
    exact merge_valid p _ (h p (by simp)) (ih fun q hq => h q (by simp [hq]))

-- Cutting off one arm recovers the bridge formula, including the response.
theorem hub_cut (m : Int) (p q : State) :
    (step m (merge p q)).a = det (step m p) q ∧
    (step m (merge p q)).b = response (step m p) q := by
  simp only [step, merge, det, response, side]
  constructor <;> grind

end Hadamard.ConnectingPaths

namespace Hadamard.ConnectingPaths

-- Attach the right rooted component to the last vertex of a nonempty spine.
def close (p q : State) (ms : List Int) (m : Int) : State :=
  step m (merge (chain p ms) q)

theorem chain_valid (ms : List Int) (p : State) (hp : Valid p) :
    Valid (chain p ms) := by
  induction ms generalizing p with
  | nil => exact hp
  | cons m ms ih => exact ih _ (preserve m p hp)

theorem close_valid (p q : State) (ms : List Int) (m : Int)
    (hp : Valid p) (hq : Valid q) : Valid (close p q ms m) :=
  preserve _ _ (merge_valid _ _ (chain_valid ms p hp) hq)

def score (d e : Int) (p q : State) (ms : List Int) : Int :=
  (4 * det (chain p ms) q - response (chain p ms) q) * d -
    det (chain p ms) q * e

theorem close_score (d e : Int) (p q : State) (ms : List Int) (m : Int) :
    (4 * (close p q ms m).a - (close p q ms m).b) * d -
      (close p q ms m).a * e = score d e p q (ms ++ [m]) := by
  obtain ⟨ha, hb⟩ := hub_cut m (chain p ms) q
  unfold close score
  rw [ha, hb]
  simp only [chain, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem score_reverse (d e : Int) (p q : State) (ms : List Int) :
    score d e p q ms = score d e q p ms.reverse := by
  obtain ⟨ha, hb⟩ := cut ms p q
  unfold score
  rw [ha, hb]
  simp only [det, response, Int.mul_comm, Int.mul_assoc, Int.add_comm]

-- A failed leading pivot cannot be rescued by a larger clique.
theorem stop_step (p : State) (m k : Int) (ha : 0 < p.a) (hm : 0 < m)
    (hk : m ≤ k) (h : (step m p).a ≤ 0) : (step k p).a ≤ 0 := by
  simp only [step] at h ⊢
  have hs : p.a < p.r := by
    apply Classical.byContradiction
    intro hn
    have := Int.mul_nonneg (Int.le_of_lt hm) (Int.sub_nonneg_of_le (Int.not_lt.mp hn))
    grind
  have := Int.mul_nonneg (Int.sub_nonneg_of_le hk) (Int.sub_nonneg_of_le (Int.le_of_lt hs))
  grind

end Hadamard.ConnectingPaths
