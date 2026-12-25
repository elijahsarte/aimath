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

end Hadamard.ForestEnvelope
