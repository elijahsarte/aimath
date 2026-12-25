import Init

namespace BlochFresh

def cubic (a b c d x y : Rat) :=
  a*x^3 + 3*b*x^2*y + 3*c*x*y^2 + d*y^3

/-- The two squared angular displacements in homogeneous coordinates. -/
theorem joint (m n h e f x y b c : Rat)
    (hb : 3*b = 2*m*e*(h+e)+n*(h+f)^2)
    (hc : 3*c = m*(h+e)^2+2*n*f*(h+f)) :
    m*x*(h*y+e*(x+y))^2 + n*y*(h*x+f*(x+y))^2 =
      cubic (m*e^2) b c (n*f^2) x y := by
  unfold cubic
  rw [hb, hc]
  grind

/-- Midpoint subdivision with the common denominator cleared. -/
theorem splitLeft (a b c d x y : Rat) :
    8 * cubic a b c d (x+y) y =
    cubic (8*a) (4*(a+b)) (2*(a+2*b+c)) (a+3*b+3*c+d) x (2*y) := by
  unfold cubic
  grind

theorem splitRight (a b c d x y : Rat) :
    8 * cubic a b c d x (x+y) =
    cubic (a+3*b+3*c+d) (2*(b+2*c+d)) (4*(c+d)) (8*d) (2*x) y := by
  unfold cubic
  grind

theorem bound (a b c d x y M : Rat) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : a ≤ M) (hb : b ≤ M) (hc : c ≤ M) (hd : d ≤ M) :
    cubic a b c d x y ≤ M*(x+y)^3 := by
  have h₁ := Rat.mul_le_mul_of_nonneg_right ha (Rat.pow_nonneg (n := 3) hx)
  have h₂ := Rat.mul_le_mul_of_nonneg_right hb (Rat.mul_nonneg (Rat.pow_nonneg (n := 2) hx) hy)
  have h₃ := Rat.mul_le_mul_of_nonneg_right hc (Rat.mul_nonneg hx (Rat.pow_nonneg (n := 2) hy))
  have h₄ := Rat.mul_le_mul_of_nonneg_right hd (Rat.pow_nonneg (n := 3) hy)
  unfold cubic
  grind


def power (a b c d t : Rat) := a+t*(b+t*(c+t*d))

def slope (b c d s : Rat) := b+2*c*s+3*d*s^2

/-- A tangent dominates when the affine Taylor remainder factor
is nonpositive at both ends. The contact need not be stationary. -/
theorem tangent (a b c d s M t : Rat) (ht : 0 ≤ t) (hu : t ≤ 1)
    (hl : c+2*d*s ≤ 0) (hr : c+d*(1+2*s) ≤ 0)
    (h0 : power a b c d s - s*slope b c d s ≤ M)
    (h1 : power a b c d s + (1-s)*slope b c d s ≤ M) :
    power a b c d t ≤ M := by
  have hx : 0 ≤ 1-t := by grind
  have fac : c+d*(t+2*s) ≤ 0 := by
    have := Rat.mul_le_mul_of_nonneg_right hl hx
    have := Rat.mul_le_mul_of_nonneg_right hr ht
    grind
  have sq : 0 ≤ (t-s)^2 := by
    by_cases h : 0 ≤ t-s
    · exact Rat.pow_nonneg h
    · have h' : 0 ≤ s-t := by grind
      have := Rat.pow_nonneg (n := 2) h'
      grind
  have rem := Rat.mul_le_mul_of_nonneg_right fac sq
  have left := Rat.mul_le_mul_of_nonneg_right h0 hx
  have right := Rat.mul_le_mul_of_nonneg_right h1 ht
  unfold power slope at *
  grind

/-- A one-sided offset and a separate square bound suffice even
when the displacement changes sign near a grid node. -/
theorem signedSquare (z delta e u : Rat) (hz : 0 ≤ z)
    (he : delta ≤ e) (hu : delta^2 ≤ u) :
    (z+delta)^2 ≤ z^2+2*z*e+u := by
  have := Rat.mul_le_mul_of_nonneg_right he hz
  grind

theorem envelope (m n h e f u v t : Rat) :
    m*(1-t)*((h*t)^2+2*h*t*e+u) +
    n*t*((h*(1-t))^2+2*h*(1-t)*f+v) =
    power (m*u) (m*(2*h*e-u)+n*(h*h+2*h*f+v))
      (m*(h*h-2*h*e)-2*n*(h*h+h*f)) ((n-m)*h*h) t := by
  unfold power
  grind

structure Node where
  angle : Rat
  weight : Rat
  degree : Rat

def Node.low (p : Node) :=
  let r := p.degree / 2000
  2*(r-r^3/3+r^5/5-r^7/7) - p.angle/1000000

def Node.high (p : Node) := p.low + 2*(p.degree/2000)^9/9
def Node.err (p : Node) := max (-p.low) p.high
def width (p q : Node) := (q.angle-p.angle)/1000000
def denom (p q : Node) :=
  max p.weight q.weight * (width p q + max p.err q.err)^2

def penalty (p q : Node) (x y t : Rat) :=
  p.weight / denom p q * (1-t) * (width p q*t + -x)^2 +
  q.weight / denom p q * t * (width p q*(1-t) + y)^2

theorem intervalSq (p : Node) (x : Rat) (hl : p.low ≤ x) (hr : x ≤ p.high) :
    x^2 ≤ p.err^2 := by
  have a : -p.low ≤ p.err := by unfold Node.err; grind
  have b : p.high ≤ p.err := by unfold Node.err; grind
  have l : 0 ≤ p.err-x := by grind
  have r : 0 ≤ p.err+x := by grind
  have := Rat.mul_nonneg l r
  grind

def upper (p q : Node) (t : Rat) :=
  let h := width p q
  let m := p.weight / denom p q
  let n := q.weight / denom p q
  m*(1-t)*((h*t)^2+2*h*t*(-p.low)+p.err^2) +
    n*t*((h*(1-t))^2+2*h*(1-t)*q.high+q.err^2)

theorem majorize (p q : Node) (x y t : Rat)
    (hx : p.low ≤ x ∧ x ≤ p.high) (hy : q.low ≤ y ∧ y ≤ q.high)
    (ht : 0 ≤ t) (hu : t ≤ 1)
    (hh : 0 ≤ width p q) (hm : 0 ≤ p.weight / denom p q)
    (hn : 0 ≤ q.weight / denom p q) :
    penalty p q x y t ≤ upper p q t := by
  have hs : 0 ≤ 1-t := by grind
  have sx := intervalSq p x hx.1 hx.2
  have l := signedSquare _ (-x) (-p.low) (p.err^2) (Rat.mul_nonneg hh ht)
    (by grind) (by grind)
  have r := signedSquare _ y q.high (q.err^2) (Rat.mul_nonneg hh hs)
    hy.2 (intervalSq q y hy.1 hy.2)
  have a := Rat.mul_le_mul_of_nonneg_left l (Rat.mul_nonneg hm hs)
  have b := Rat.mul_le_mul_of_nonneg_left r (Rat.mul_nonneg hn ht)
  unfold penalty upper
  grind

theorem monoSq (a b : Rat) (ha : 0 ≤ a) (hab : a ≤ b) : a^2 ≤ b^2 := by
  have := Rat.mul_nonneg (show 0 ≤ b-a by grind) (show 0 ≤ b+a by grind)
  grind

/-- At an interior witness both displacements are positive throughout the box. -/
theorem witness (p q : Node) (s M x y : Rat)
    (hx : p.low ≤ x ∧ x ≤ p.high) (hy : q.low ≤ y ∧ y ≤ q.high)
    (hl : 0 ≤ width p q*s + -p.high) (hr : 0 ≤ width p q*(1-s)+q.low)
    (hm : 0 ≤ p.weight / denom p q * (1-s))
    (hn : 0 ≤ q.weight / denom p q * s)
    (hv : M ≤ penalty p q p.high q.low s) : M ≤ penalty p q x y s := by
  have a := Rat.mul_le_mul_of_nonneg_left
    (monoSq _ (width p q*s + -x) hl (by grind)) hm
  have b := Rat.mul_le_mul_of_nonneg_left
    (monoSq _ (width p q*(1-s)+y) hr (by grind)) hn
  unfold penalty at *
  grind

end BlochFresh

-- Generated by certificates.py
namespace BlochFresh
def node76962 : Node := ⟨76962, 423779577360, 77⟩
def node80956 : Node := ⟨80956, 423391108000, 81⟩
def node84949 : Node := ⟨84949, 444012757850, 85⟩
def node88941 : Node := ⟨88941, 443924257690, 89⟩
def node92933 : Node := ⟨92933, 456447275140, 93⟩
def node96924 : Node := ⟨96924, 439165358000, 97⟩
def node100914 : Node := ⟨100914, 438222439920, 101⟩
def node104904 : Node := ⟨104904, 433309570740, 105⟩

theorem segment76962 (x y : Rat)
    (hx : node76962.low ≤ x ∧ x ≤ node76962.high)
    (hy : node80956.low ≤ y ∧ y ≤ node80956.high)
    (t : Rat) (ht : 0 ≤ t) (hu : t ≤ 1) :
    penalty node76962 node80956 x y t ≤ (2498259123/10000000000) := by
  refine Rat.le_trans (majorize _ _ _ _ _ hx hy ht hu ?_ ?_ ?_) ?_ <;> try decide +kernel
  unfold upper
  dsimp only
  rw [envelope]
  apply tangent _ _ _ _ (140769760152537/281474976710656) _ t ht hu <;> decide +kernel

theorem sample76962 (x y : Rat)
    (hx : node76962.low ≤ x ∧ x ≤ node76962.high)
    (hy : node80956.low ≤ y ∧ y ≤ node80956.high) :
    ∃ t : Rat, 0 ≤ t ∧ t ≤ 1 ∧ (1249129561/5000000000) ≤ penalty node76962 node80956 x y t := by
  refine ⟨(140769760152537/281474976710656), ?_, ?_, witness _ _ _ _ _ _ hx hy ?_ ?_ ?_ ?_ ?_⟩ <;> decide +kernel

theorem belowWinner76962 (x y : Rat)
    (hx : node76962.low ≤ x ∧ x ≤ node76962.high)
    (hy : node80956.low ≤ y ∧ y ≤ node80956.high)
    (t : Rat) (ht : 0 ≤ t) (hu : t ≤ 1) :
    penalty node76962 node80956 x y t < (9765247/39062500) := by
  have h := segment76962 x y hx hy t ht hu
  have gap : ((2498259123/10000000000) : Rat) < (9765247/39062500) := by decide +kernel
  grind

theorem segment80956 (x y : Rat)
    (hx : node80956.low ≤ x ∧ x ≤ node80956.high)
    (hy : node84949.low ≤ y ∧ y ≤ node84949.high)
    (t : Rat) (ht : 0 ≤ t) (hu : t ≤ 1) :
    penalty node80956 node84949 x y t ≤ (2442130691/10000000000) := by
  refine Rat.le_trans (majorize _ _ _ _ _ hx hy ht hu ?_ ?_ ?_) ?_ <;> try decide +kernel
  unfold upper
  dsimp only
  rw [envelope]
  apply tangent _ _ _ _ (139065345238841/281474976710656) _ t ht hu <;> decide +kernel

theorem sample80956 (x y : Rat)
    (hx : node80956.low ≤ x ∧ x ≤ node80956.high)
    (hy : node84949.low ≤ y ∧ y ≤ node84949.high) :
    ∃ t : Rat, 0 ≤ t ∧ t ≤ 1 ∧ (244213069/1000000000) ≤ penalty node80956 node84949 x y t := by
  refine ⟨(139065345238841/281474976710656), ?_, ?_, witness _ _ _ _ _ _ hx hy ?_ ?_ ?_ ?_ ?_⟩ <;> decide +kernel

theorem belowWinner80956 (x y : Rat)
    (hx : node80956.low ≤ x ∧ x ≤ node80956.high)
    (hy : node84949.low ≤ y ∧ y ≤ node84949.high)
    (t : Rat) (ht : 0 ≤ t) (hu : t ≤ 1) :
    penalty node80956 node84949 x y t < (9765247/39062500) := by
  have h := segment80956 x y hx hy t ht hu
  have gap : ((2442130691/10000000000) : Rat) < (9765247/39062500) := by decide +kernel
  grind

theorem segment84949 (x y : Rat)
    (hx : node84949.low ≤ x ∧ x ≤ node84949.high)
    (hy : node88941.low ≤ y ∧ y ≤ node88941.high)
    (t : Rat) (ht : 0 ≤ t) (hu : t ≤ 1) :
    penalty node84949 node88941 x y t ≤ (1249951617/5000000000) := by
  refine Rat.le_trans (majorize _ _ _ _ _ hx hy ht hu ?_ ?_ ?_) ?_ <;> try decide +kernel
  unfold upper
  dsimp only
  rw [envelope]
  apply tangent _ _ _ _ (140744501193203/281474976710656) _ t ht hu <;> decide +kernel

theorem sample84949 (x y : Rat)
    (hx : node84949.low ≤ x ∧ x ≤ node84949.high)
    (hy : node88941.low ≤ y ∧ y ≤ node88941.high) :
    ∃ t : Rat, 0 ≤ t ∧ t ≤ 1 ∧ (9765247/39062500) ≤ penalty node84949 node88941 x y t := by
  refine ⟨(140744501193203/281474976710656), ?_, ?_, witness _ _ _ _ _ _ hx hy ?_ ?_ ?_ ?_ ?_⟩ <;> decide +kernel

theorem segment88941 (x y : Rat)
    (hx : node88941.low ≤ x ∧ x ≤ node88941.high)
    (hy : node92933.low ≤ y ∧ y ≤ node92933.high)
    (t : Rat) (ht : 0 ≤ t) (hu : t ≤ 1) :
    penalty node88941 node92933 x y t ≤ (616276333/2500000000) := by
  refine Rat.le_trans (majorize _ _ _ _ _ hx hy ht hu ?_ ?_ ?_) ?_ <;> try decide +kernel
  unfold upper
  dsimp only
  rw [envelope]
  apply tangent _ _ _ _ (139758762716449/281474976710656) _ t ht hu <;> decide +kernel

theorem sample88941 (x y : Rat)
    (hx : node88941.low ≤ x ∧ x ≤ node88941.high)
    (hy : node92933.low ≤ y ∧ y ≤ node92933.high) :
    ∃ t : Rat, 0 ≤ t ∧ t ≤ 1 ∧ (2465105331/10000000000) ≤ penalty node88941 node92933 x y t := by
  refine ⟨(139758762716449/281474976710656), ?_, ?_, witness _ _ _ _ _ _ hx hy ?_ ?_ ?_ ?_ ?_⟩ <;> decide +kernel

theorem belowWinner88941 (x y : Rat)
    (hx : node88941.low ≤ x ∧ x ≤ node88941.high)
    (hy : node92933.low ≤ y ∧ y ≤ node92933.high)
    (t : Rat) (ht : 0 ≤ t) (hu : t ≤ 1) :
    penalty node88941 node92933 x y t < (9765247/39062500) := by
  have h := segment88941 x y hx hy t ht hu
  have gap : ((616276333/2500000000) : Rat) < (9765247/39062500) := by decide +kernel
  grind

theorem segment92933 (x y : Rat)
    (hx : node92933.low ≤ x ∧ x ≤ node92933.high)
    (hy : node96924.low ≤ y ∧ y ≤ node96924.high)
    (t : Rat) (ht : 0 ≤ t) (hu : t ≤ 1) :
    penalty node92933 node96924 x y t ≤ (2452820919/10000000000) := by
  refine Rat.le_trans (majorize _ _ _ _ _ hx hy ht hu ?_ ?_ ?_) ?_ <;> try decide +kernel
  unfold upper
  dsimp only
  rw [envelope]
  apply tangent _ _ _ _ (142094963966021/281474976710656) _ t ht hu <;> decide +kernel

theorem sample92933 (x y : Rat)
    (hx : node92933.low ≤ x ∧ x ≤ node92933.high)
    (hy : node96924.low ≤ y ∧ y ≤ node96924.high) :
    ∃ t : Rat, 0 ≤ t ∧ t ≤ 1 ∧ (1226410459/5000000000) ≤ penalty node92933 node96924 x y t := by
  refine ⟨(142094963966021/281474976710656), ?_, ?_, witness _ _ _ _ _ _ hx hy ?_ ?_ ?_ ?_ ?_⟩ <;> decide +kernel

theorem belowWinner92933 (x y : Rat)
    (hx : node92933.low ≤ x ∧ x ≤ node92933.high)
    (hy : node96924.low ≤ y ∧ y ≤ node96924.high)
    (t : Rat) (ht : 0 ≤ t) (hu : t ≤ 1) :
    penalty node92933 node96924 x y t < (9765247/39062500) := by
  have h := segment92933 x y hx hy t ht hu
  have gap : ((2452820919/10000000000) : Rat) < (9765247/39062500) := by decide +kernel
  grind

theorem segment96924 (x y : Rat)
    (hx : node96924.low ≤ x ∧ x ≤ node96924.high)
    (hy : node100914.low ≤ y ∧ y ≤ node100914.high)
    (t : Rat) (ht : 0 ≤ t) (hu : t ≤ 1) :
    penalty node96924 node100914 x y t ≤ (2497252533/10000000000) := by
  refine Rat.le_trans (majorize _ _ _ _ _ hx hy ht hu ?_ ?_ ?_) ?_ <;> try decide +kernel
  unfold upper
  dsimp only
  rw [envelope]
  apply tangent _ _ _ _ (140813104976107/281474976710656) _ t ht hu <;> decide +kernel

theorem sample96924 (x y : Rat)
    (hx : node96924.low ≤ x ∧ x ≤ node96924.high)
    (hy : node100914.low ≤ y ∧ y ≤ node100914.high) :
    ∃ t : Rat, 0 ≤ t ∧ t ≤ 1 ∧ (2497252531/10000000000) ≤ penalty node96924 node100914 x y t := by
  refine ⟨(140813104976107/281474976710656), ?_, ?_, witness _ _ _ _ _ _ hx hy ?_ ?_ ?_ ?_ ?_⟩ <;> decide +kernel

theorem belowWinner96924 (x y : Rat)
    (hx : node96924.low ≤ x ∧ x ≤ node96924.high)
    (hy : node100914.low ≤ y ∧ y ≤ node100914.high)
    (t : Rat) (ht : 0 ≤ t) (hu : t ≤ 1) :
    penalty node96924 node100914 x y t < (9765247/39062500) := by
  have h := segment96924 x y hx hy t ht hu
  have gap : ((2497252533/10000000000) : Rat) < (9765247/39062500) := by decide +kernel
  grind

theorem segment100914 (x y : Rat)
    (hx : node100914.low ≤ x ∧ x ≤ node100914.high)
    (hy : node104904.low ≤ y ∧ y ≤ node104904.high)
    (t : Rat) (ht : 0 ≤ t) (hu : t ≤ 1) :
    penalty node100914 node104904 x y t ≤ (2484895341/10000000000) := by
  refine Rat.le_trans (majorize _ _ _ _ _ hx hy ht hu ?_ ?_ ?_) ?_ <;> try decide +kernel
  unfold upper
  dsimp only
  rw [envelope]
  apply tangent _ _ _ _ (141134266939605/281474976710656) _ t ht hu <;> decide +kernel

theorem sample100914 (x y : Rat)
    (hx : node100914.low ≤ x ∧ x ≤ node100914.high)
    (hy : node104904.low ≤ y ∧ y ≤ node104904.high) :
    ∃ t : Rat, 0 ≤ t ∧ t ≤ 1 ∧ (2484895339/10000000000) ≤ penalty node100914 node104904 x y t := by
  refine ⟨(141134266939605/281474976710656), ?_, ?_, witness _ _ _ _ _ _ hx hy ?_ ?_ ?_ ?_ ?_⟩ <;> decide +kernel

theorem belowWinner100914 (x y : Rat)
    (hx : node100914.low ≤ x ∧ x ≤ node100914.high)
    (hy : node104904.low ≤ y ∧ y ≤ node104904.high)
    (t : Rat) (ht : 0 ≤ t) (hu : t ≤ 1) :
    penalty node100914 node104904 x y t < (9765247/39062500) := by
  have h := segment100914 x y hx hy t ht hu
  have gap : ((2484895341/10000000000) : Rat) < (9765247/39062500) := by decide +kernel
  grind

end BlochFresh
