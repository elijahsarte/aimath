import Init

namespace Hadamard.ForestEnvelope

structure Point where
  a : Int
  b : Int

def join (p q : Point) : Point :=
  ⟨p.a*q.a, p.b*q.a+p.a*q.b⟩

def score (s c : Int) (p : Point) := s*p.a-c*p.b

def Family := Point → Prop

def product (f g : Family) : Family :=
  fun r => ∃ p q, f p ∧ g q ∧ r = join p q

def positive (f : Family) := ∀ p, f p → 0 < p.a

-- Every original score can be matched or improved by a retained point.
def covers (small large : Family) :=
  ∀ s c : Int, 0 ≤ c → ∀ p, large p →
    ∃ q, small q ∧ score s c p ≤ score s c q

theorem left (s c : Int) (p q : Point) :
    score s c (join p q) = score (s*q.a-c*q.b) (c*q.a) p := by
  unfold score join
  grind

theorem right (s c : Int) (p q : Point) :
    score s c (join p q) = score (s*p.a-c*p.b) (c*p.a) q := by
  unfold score join
  grind

theorem compress {f g u v : Family} (hf : covers u f) (hg : covers v g)
    (hu : positive u) (hp : positive g) :
    covers (product u v) (product f g) := by
  intro s c hc r hr
  obtain ⟨p, q, fp, gq, rfl⟩ := hr
  obtain ⟨x, ux, h₁⟩ := hf (s*q.a-c*q.b) (c*q.a)
    (Int.mul_nonneg hc (Int.le_of_lt (hp q gq))) p fp
  obtain ⟨y, vy, h₂⟩ := hg (s*x.a-c*x.b) (c*x.a)
    (Int.mul_nonneg hc (Int.le_of_lt (hu x ux))) q gq
  refine ⟨join x y, ⟨x, y, ux, vy, rfl⟩, Int.le_trans (b := score s c (join x q)) ?_ ?_⟩
  · rw [left, left s c x q]
    exact h₁
  · rw [right s c x q, right s c x y]
    exact h₂

theorem prune {f g h : Family} (hg : covers g f) (hh : covers h g) :
    covers h f := by
  intro s c hc p fp
  obtain ⟨q, gq, pq⟩ := hg s c hc p fp
  obtain ⟨r, hr, qr⟩ := hh s c hc q gq
  exact ⟨r, hr, Int.le_trans pq qr⟩

-- Pool all admissible first-component sizes before the next hull reduction.
theorem pool {ι : Type} {f g : ι → Family} (h : ∀ i, covers (g i) (f i)) :
    covers (fun p => ∃ i, g i p) (fun p => ∃ i, f i p) := by
  intro s c hc p hp
  obtain ⟨i, hi⟩ := hp
  obtain ⟨q, hq, pq⟩ := h i s c hc p hi
  exact ⟨q, ⟨i, hq⟩, pq⟩

-- Below the leftmost clique point, compare response per determinant.
theorem positiveScore (p q : Point) (s c : Int) (hc : 0 ≤ c)
    (hp : 0 < p.a) (ha : p.a < q.a) (hb : p.a*q.b ≤ q.a*p.b)
    (hs : 0 < score s c p) : score s c p < score s c q := by
  have h₁ := Int.mul_le_mul_of_nonneg_left hb hc
  have h₂ := Int.mul_lt_mul_of_pos_right ha hs
  apply Classical.byContradiction
  intro h
  have h₃ := Int.mul_le_mul_of_nonneg_left (Int.not_lt.mp h) (Int.le_of_lt hp)
  unfold score at h₂ h₃
  grind

-- Only strictly positive objectives need witnesses. This permits discarding
-- singular and indefinite candidates after each complete join.
def improves (p : Point) (f : Family) :=
  ∀ s c : Int, 0 ≤ c → 0 < score s c p →
    ∃ x, f x ∧ 0 < x.a ∧ 0 < x.b ∧ score s c p ≤ score s c x

def complete (p q : Point) : Point :=
  ⟨p.a*q.a-p.b*q.b, p.b*q.a+p.a*q.b-2*p.b*q.b⟩

def cost (q : Point) (s c : Int) := s*q.b+c*(q.a-2*q.b)

theorem pullback (p q : Point) (s c : Int) :
    score s c (complete p q) =
      score (s*q.a-c*q.b) (cost q s c) p := by
  unfold score complete cost
  grind

-- The same square controls both the sign of the cost and feasibility.
theorem squareBound (p q : Point) (s c : Int) (ha : 0 < p.a)
    (hc : 0 ≤ c) (hb : 0 < q.b) (hs : 0 < score s c (complete p q)) :
    0 < cost q s c * (complete p q).a := by
  have h := Int.mul_pos hb hs
  have sq : 0 ≤ (q.a-q.b)*(q.a-q.b) := by
    by_cases h : 0 ≤ q.a-q.b
    · exact Int.mul_nonneg h h
    · have hi : q.a-q.b ≤ 0 := by omega
      exact Int.mul_nonneg_of_nonpos_of_nonpos hi hi
  have hn := Int.mul_nonneg (Int.mul_nonneg hc (Int.le_of_lt ha))
    sq
  have he : cost q s c * (complete p q).a =
      q.b * score s c (complete p q) + c*p.a*((q.a-q.b)*(q.a-q.b)) := by
    unfold cost score complete
    grind
  rw [he]
  omega

theorem replaceComplete {p q : Point} {f : Family} (hp : improves p f)
    (ha : 0 < p.a) (hb : 0 < q.b) (hd : 0 < (complete p q).a)
    (s c : Int) (hc : 0 ≤ c) (hs : 0 < score s c (complete p q)) :
    ∃ x, f x ∧ 0 < x.a ∧ 0 < x.b ∧ 0 < (complete x q).a ∧
      score s c (complete p q) ≤ score s c (complete x q) := by
  have hk := squareBound p q s c ha hc hb hs
  have ht : 0 < cost q s c := by
    apply Classical.byContradiction
    intro hh
    have h := Int.not_lt.mp hh
    have := Int.mul_nonpos_of_nonpos_of_nonneg h (Int.le_of_lt hd)
    omega
  have hs' := hs
  rw [pullback] at hs'
  obtain ⟨x, fx, hx, hy, he⟩ := hp _ _ (Int.le_of_lt ht) hs'
  rw [← pullback, ← pullback] at he
  refine ⟨x, fx, hx, hy, ?_, he⟩
  have hz := squareBound x q s c hx hc hb (Int.lt_of_lt_of_le hs he)
  apply Classical.byContradiction
  intro hh
  have h := Int.not_lt.mp hh
  have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt ht) h
  omega

theorem completeSwap (p q : Point) : complete p q = complete q p := by
  simp only [complete, Point.mk.injEq]
  constructor <;> grind

-- A finite comparison on the two reduced families suffices at this node.
theorem completeClosure {p q : Point} {f g t : Family}
    (hp : improves p f) (hq : improves q g)
    (ha : 0 < p.a) (hb : 0 < q.b) (hd : 0 < (complete p q).a)
    (test : ∀ x y, f x → g y → 0 < (complete x y).a → improves (complete x y) t) :
    improves (complete p q) t := by
  intro s c hc hs
  obtain ⟨x, fx, xa, xb, dx, ex⟩ := replaceComplete hp ha hb hd s c hc hs
  rw [completeSwap x q] at dx ex
  have qa : 0 < q.a := by
    have h := Int.mul_pos hb xb
    simp only [complete] at dx
    apply Classical.byContradiction
    intro hn
    have := Int.mul_nonpos_of_nonpos_of_nonneg (Int.not_lt.mp hn) (Int.le_of_lt xa)
    omega
  obtain ⟨y, gy, _, _, dy, ey⟩ :=
    replaceComplete hq qa xb dx s c hc (Int.lt_of_lt_of_le hs ex)
  rw [completeSwap y x] at dy ey
  have e := Int.le_trans ex ey
  obtain ⟨z, tz, za, zb, ez⟩ := test x y fx gy dy s c hc (Int.lt_of_lt_of_le hs e)
  exact ⟨z, tz, za, zb, Int.le_trans e ez⟩

theorem unionClosure {p q : Point} {f g : Family}
    (hp : improves p f) (hq : improves q g) (ha : 0 < q.a) :
    improves (join p q) (product f g) := by
  intro s c hc hs
  rw [left] at hs
  obtain ⟨x, fx, xa, xb, ex⟩ := hp _ _ (Int.mul_nonneg hc (Int.le_of_lt ha)) hs
  rw [← left, ← left] at ex
  rw [← left] at hs
  have ht := Int.lt_of_lt_of_le hs ex
  rw [right] at ht
  obtain ⟨y, gy, ya, yb, ey⟩ := hq _ _ (Int.mul_nonneg hc (Int.le_of_lt xa)) ht
  rw [← right, ← right] at ey
  exact ⟨join x y, ⟨x, y, fx, gy, rfl⟩, Int.mul_pos xa ya,
    Int.add_pos (Int.mul_pos xb ya) (Int.mul_pos xa yb), Int.le_trans ex ey⟩

-- The exterior has determinant d and response numerators e (all ones),
-- r (neighbour indicator) and t (mixed). d*w = e*r - t^2.
structure Exterior where
  d : Int
  e : Int
  r : Int
  t : Int
  w : Int
  detPos : 0 < d
  probePos : 0 < r
  minor : d*w = e*r-t*t

namespace Exterior

def attach (m : Exterior) (p : Point) : Point :=
  ⟨m.d*p.a-m.r*p.b, m.e*p.a+(m.d-2*m.t-m.w)*p.b⟩

def cost (m : Exterior) (s c : Int) :=
  s*m.r+c*(m.d-2*m.t-m.w)

theorem pull (m : Exterior) (p : Point) (s c : Int) :
    score s c (m.attach p) = score (s*m.d-c*m.e) (m.cost s c) p := by
  unfold score attach cost
  grind

theorem bound (m : Exterior) (p : Point) (s c : Int)
    (ha : 0 < p.a) (hc : 0 ≤ c) (hs : 0 < score s c (m.attach p)) :
    0 < m.cost s c * (m.attach p).a := by
  have id : m.cost s c * (m.attach p).a =
      m.r * score s c (m.attach p) + c*p.a*((m.d-m.t)*(m.d-m.t)) := by
    have h := congrArg (fun z : Int => c*p.a*z) m.minor
    unfold cost score attach
    grind
  rw [id]
  exact Int.add_pos_of_pos_of_nonneg (Int.mul_pos m.probePos hs)
    (Int.mul_nonneg (Int.mul_nonneg hc (Int.le_of_lt ha)) (by
      by_cases h : 0 ≤ m.d-m.t
      · exact Int.mul_nonneg h h
      · have hn : m.d-m.t ≤ 0 := by omega
        exact Int.mul_nonneg_of_nonpos_of_nonpos hn hn))

theorem replaceModule (m : Exterior) {p : Point} {f : Family}
    (hp : improves p f) (ha : 0 < p.a) (hd : 0 < (m.attach p).a)
    (s c : Int) (hc : 0 ≤ c) (hs : 0 < score s c (m.attach p)) :
    ∃ x, f x ∧ 0 < x.a ∧ 0 < x.b ∧ 0 < (m.attach x).a ∧
      score s c (m.attach p) ≤ score s c (m.attach x) := by
  have hl : 0 < m.cost s c := by
    have h := m.bound p s c ha hc hs
    apply Classical.byContradiction
    intro hn
    have := Int.mul_nonpos_of_nonpos_of_nonneg (Int.not_lt.mp hn) (Int.le_of_lt hd)
    omega
  have h := hs
  rw [pull] at h
  obtain ⟨x, fx, xa, xb, ex⟩ := hp _ _ (Int.le_of_lt hl) h
  rw [← pull, ← pull] at ex
  refine ⟨x, fx, xa, xb, ?_, ex⟩
  have hx := m.bound x s c xa hc (Int.lt_of_lt_of_le hs ex)
  apply Classical.byContradiction
  intro hn
  have := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hl) (Int.not_lt.mp hn)
  omega

-- Two exteriors coupled along their probes.
def bridgePair (m n : Exterior) : Point :=
  ⟨m.d*n.d-m.r*n.r, m.e*n.d+m.d*n.e-m.w*n.r-n.w*m.r-2*m.t*n.t⟩

theorem bridgeResponse (m n : Exterior) :
    (m.bridgePair n).b * (m.d*n.d) =
      (m.e*n.d+m.d*n.e)*(m.bridgePair n).a +
      m.t*m.t*n.r*n.d + n.t*n.t*m.r*m.d - 2*m.t*n.t*m.d*n.d := by
  have h := congrArg (fun z : Int => z*n.r*n.d) m.minor
  have k := congrArg (fun z : Int => z*m.r*m.d) n.minor
  unfold bridgePair
  grind

theorem halfMinor (p q : Point) :
    (complete p q).a * (p.b*q.b) =
      (complete p q).b * (p.a*q.b) - ((p.a-p.b)*q.b)*((p.a-p.b)*q.b) := by
  unfold complete
  grind

-- Disjoint union with the probes concatenated. The cross terms in the
-- second minor let us stay over the integers at every stage.
def parallelArms (m n : Exterior) : Exterior where
  d := m.d*n.d
  e := m.e*n.d+m.d*n.e
  r := m.r*n.d+m.d*n.r
  t := m.t*n.d+m.d*n.t
  w := m.w*n.d+m.d*n.w+m.e*n.r+m.r*n.e-2*m.t*n.t
  detPos := Int.mul_pos m.detPos n.detPos
  probePos := Int.add_pos (Int.mul_pos m.probePos n.detPos)
    (Int.mul_pos m.detPos n.probePos)
  minor := by
    have h := congrArg (fun z : Int => z*n.d*n.d) m.minor
    have k := congrArg (fun z : Int => z*m.d*m.d) n.minor
    grind

theorem response (m : Exterior) (p : Point) :
    m.d*(m.attach p).b = m.e*(m.attach p).a + p.b*(m.d-m.t)^2 := by
  have h := congrArg (fun z : Int => z*p.b) m.minor
  unfold attach
  grind

-- Move the probe to the newly attached module for the next tree step.
def extendArm (m : Exterior) (p : Point) (hb : 0 < p.b)
    (hd : 0 < (m.attach p).a) : Exterior where
  d := (m.attach p).a
  e := (m.attach p).b
  r := m.d*p.b
  t := (m.d-m.t)*p.b
  w := m.e*p.b
  detPos := hd
  probePos := Int.mul_pos m.detPos hb
  minor := by
    have h := congrArg (fun z : Int => z*p.b) (m.response p)
    grind

def leaf (p : Point) (ha : 0 < p.a) (hb : 0 < p.b) : Exterior :=
  ⟨p.a, p.b, p.b, p.b, 0, ha, hb, by grind⟩

-- Two disjoint K5s at each end, three singletons in between.
theorem pathFiveWitness :
    let clique : Point := ⟨10*5^4, 5*5^4⟩
    let tip := join clique clique
    let arm := (leaf tip (by decide +revert) (by decide +revert)).extendArm
      ⟨6, 1⟩ (by decide) (by decide +revert)
    let result := (arm.parallelArms arm).attach ⟨6, 1⟩
    0 < result.a ∧ score 4 1 result = 389099121093750000 := by
  decide

end Exterior

end Hadamard.ForestEnvelope
