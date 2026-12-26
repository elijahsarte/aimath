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

theorem diffSq (t s : Rat) : 0 ≤ (t-s)^2 := by
  by_cases h : 0 ≤ t-s
  · exact Rat.pow_nonneg h
  · have := Rat.pow_nonneg (n := 2) (show 0 ≤ s-t by grind)
    grind

/-- A tangent dominates when the affine Taylor remainder factor
is bounded above by −K at both ends. The contact need not be stationary. -/
theorem tangent (a b c d s M K t : Rat) (ht : 0 ≤ t) (hu : t ≤ 1)
    (hl : c+2*d*s ≤ -K) (hr : c+d*(1+2*s) ≤ -K)
    (h0 : power a b c d s - s*slope b c d s ≤ M)
    (h1 : power a b c d s + (1-s)*slope b c d s ≤ M) :
    power a b c d t + K*(t-s)^2 ≤ M := by
  have hx : 0 ≤ 1-t := by grind
  have fac : c+d*(t+2*s) ≤ -K := by
    have := Rat.mul_le_mul_of_nonneg_right hl hx
    have := Rat.mul_le_mul_of_nonneg_right hr ht
    grind
  have sq := diffSq t s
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


/-- A uniform weighted Jensen surplus for the actual offsets. The quadratic
coefficient is largest at the high-left, low-right corner. -/
theorem weighted (p q : Node) (x y t u : Rat)
    (j : Rat) (hj : 0 ≤ j ∧ j ≤ 1)
    (hx : x ≤ p.high) (hy : q.low ≤ y)
    (ht : 0 ≤ t ∧ t ≤ 1) (hu : 0 ≤ u ∧ u ≤ 1)
    (hm : 0 ≤ p.weight / denom p q * width p q)
    (hn : 0 ≤ q.weight / denom p q * width p q)
    (hc : let h := width p q
          let m := p.weight / denom p q
          let n := q.weight / denom p q
          let c := m*(h*h+2*h*p.high)-2*n*(h*h+h*q.low)
          c ≤ -(9/10) ∧ c+3*(n-m)*h*h ≤ -(9/10)) :
    (1-j)*penalty p q x y t + j*penalty p q x y u +
      (9/10)*j*(1-j)*(t-u)^2 ≤ penalty p q x y ((1-j)*t+j*u) := by
  let h := width p q
  let m := p.weight / denom p q
  let n := q.weight / denom p q
  let v := (1-j)*t+j*u
  have j0 : 0 ≤ 1-j := by grind
  have hv : 0 ≤ v ∧ v ≤ 1 := by
    have := Rat.mul_nonneg j0 ht.1
    have := Rat.mul_nonneg hj.1 hu.1
    have := Rat.mul_le_mul_of_nonneg_left ht.2 j0
    have := Rat.mul_le_mul_of_nonneg_left hu.2 hj.1
    unfold v
    grind
  let w := (t+u+v)/3
  have hw : 3*w = t+u+v := by unfold w; grind
  have hw0 : 0 ≤ w := by grind
  have hw1 : 0 ≤ 1-w := by grind
  have a := Rat.mul_le_mul_of_nonneg_right hc.1 hw1
  have b := Rat.mul_le_mul_of_nonneg_right hc.2 hw0
  have l := Rat.mul_le_mul_of_nonneg_left hx hm
  have r := Rat.mul_le_mul_of_nonneg_left hy hn
  have fac : m*(h*h+2*h*x)-2*n*(h*h+h*y)+3*(n-m)*h*h*w ≤ -(9/10) := by
    unfold m n h
    grind
  have sq := diffSq t u
  have rem := Rat.mul_le_mul_of_nonneg_right fac sq
  have bound := Rat.mul_le_mul_of_nonneg_right rem (Rat.mul_nonneg hj.1 j0)
  unfold m n h w v at bound
  unfold penalty
  grind


theorem midpoint (p q : Node) (x y t u : Rat)
    (hx : x ≤ p.high) (hy : q.low ≤ y)
    (ht : 0 ≤ t ∧ t ≤ 1) (hu : 0 ≤ u ∧ u ≤ 1)
    (hm : 0 ≤ p.weight / denom p q * width p q)
    (hn : 0 ≤ q.weight / denom p q * width p q)
    (hc : let h := width p q
          let m := p.weight / denom p q
          let n := q.weight / denom p q
          let c := m*(h*h+2*h*p.high)-2*n*(h*h+h*q.low)
          c ≤ -(9/10) ∧ c+3*(n-m)*h*h ≤ -(9/10)) :
    2*(penalty p q x y t + penalty p q x y u) + (9/10)*(t-u)^2 ≤
      4*penalty p q x y ((t+u)/2) := by
  have h := weighted p q x y t u (1/2) (by decide +kernel) hx hy ht hu hm hn hc
  have eq : (1-1/2)*t+1/2*u = (t+u)/2 := by grind
  rw [eq] at h
  grind

/-- Interpolating two approximate contacts for objectives f(z) + price*z. -/
theorem blendRegret (f : Rat → Rat) (a b s u t j K R : Rat)
    (hj : 0 ≤ j ∧ j ≤ 1)
    (ha : f t+a*t ≤ f s+a*s+R)
    (hb : f t+b*t ≤ f u+b*u+R)
    (hc : (1-j)*f s+j*f u+K*j*(1-j)*(s-u)^2 ≤ f ((1-j)*s+j*u)) :
    f t+((1-j)*a+j*b)*t ≤
      f ((1-j)*s+j*u)+((1-j)*a+j*b)*((1-j)*s+j*u)+R+
      j*(1-j)*((b-a)*(u-s)-K*(u-s)^2) := by
  have h := Rat.mul_le_mul_of_nonneg_left ha (show 0 ≤ 1-j by grind)
  have g := Rat.mul_le_mul_of_nonneg_left hb hj.1
  grind


def IsPeak (f : Rat → Rat) (t : Rat) :=
  (0 ≤ t ∧ t ≤ 1) ∧ ∀ u, 0 ≤ u → u ≤ 1 → f u ≤ f t

theorem uniquePeak (f : Rat → Rat)
    (mid : ∀ t u : Rat, (0 ≤ t ∧ t ≤ 1) → (0 ≤ u ∧ u ≤ 1) →
      2*(f t + f u) + (9/10)*(t-u)^2 ≤ 4*f ((t+u)/2))
    (t u : Rat) (ht : IsPeak f t) (hu : IsPeak f u) : t = u := by
  have a := ht.1
  have b := hu.1
  have c := mid t u a b
  have l := ht.2 ((t+u)/2) (by grind) (by grind)
  have r := hu.2 ((t+u)/2) (by grind) (by grind)
  by_cases h : t < u
  · have pos : 0 < u-t := by grind
    have := Rat.mul_pos pos pos
    grind
  · by_cases k : u < t
    · have pos : 0 < t-u := by grind
      have := Rat.mul_pos pos pos
      grind
    · grind

theorem locate (v s t M L r : Rat)
    (cap : v + (9/10)*(t-s)^2 ≤ M) (floor : L ≤ v)
    (gap : M-L < (9/10)*r^2) (hr : 0 ≤ r) :
    s-r < t ∧ t < s+r := by
  constructor
  · apply Classical.byContradiction
    intro hyp
    have := monoSq r (s-t) hr (by grind)
    grind
  · apply Classical.byContradiction
    intro hyp
    have := monoSq r (t-s) hr (by grind)
    grind

/-- The larger endpoint of the priced tangent bounds the whole box.
The retained square measures the loss away from the contact. -/
theorem pricedLine (a b c d v t s A B k : Rat)
    (hv : v ≤ power a b c d t) (hk : 0 ≤ k)
    (ht : 0 ≤ t ∧ t ≤ 1) (hs : 0 ≤ s ∧ s ≤ 1)
    (hc : c ≤ -(9/10) ∧ c+3*d ≤ -(9/10)) :
    let z := A+(B-A)*s+k*power a b c d s
    let g := B-A+k*slope b c d s
    A+(B-A)*t+k*v+k*(9/10)*(t-s)^2 ≤ z+g*(t-s) := by
  intro z g
  have fac : c+d*(t+2*s) ≤ -(9/10) := by
    have h₁ := Rat.mul_le_mul_of_nonneg_right hc.1
      (show 0 ≤ 3-t-2*s by grind)
    have h₂ := Rat.mul_le_mul_of_nonneg_right hc.2
      (show 0 ≤ t+2*s by grind)
    grind
  have rem := Rat.mul_le_mul_of_nonneg_right fac (diffSq t s)
  have h : v+(9/10)*(t-s)^2 ≤ power a b c d s+slope b c d s*(t-s) := by
    unfold power slope at *
    grind
  have hscaled := Rat.mul_le_mul_of_nonneg_left h hk
  show A+(B-A)*t+k*v+k*(9/10)*(t-s)^2 ≤ z+g*(t-s)
  unfold z g
  grind

theorem boxTangent (a b c d v t s l r A B k : Rat)
    (hv : v ≤ power a b c d t) (hk : 0 ≤ k)
    (ht : 0 ≤ t ∧ t ≤ 1) (hs : 0 ≤ s ∧ s ≤ 1)
    (hb : l ≤ t ∧ t ≤ r)
    (hc : c ≤ -(9/10) ∧ c+3*d ≤ -(9/10)) :
    let z := A+(B-A)*s+k*power a b c d s
    let g := B-A+k*slope b c d s
    A+(B-A)*t+k*v+k*(9/10)*(t-s)^2 ≤ max (z+g*(l-s)) (z+g*(r-s)) := by
  intro z g
  have hline := pricedLine a b c d v t s A B k hv hk ht hs hc
  apply Rat.le_trans hline
  by_cases hg : 0 ≤ g
  · have := Rat.mul_le_mul_of_nonneg_left hb.2 hg
    grind
  · have := Rat.mul_le_mul_of_nonneg_left hb.1 (show 0 ≤ -g by grind)
    grind

def upperSlope (p q : Node) (s : Rat) :=
  let h := width p q
  let m := p.weight / denom p q
  let n := q.weight / denom p q
  slope (m*(2*h*(-p.low)-p.err^2)+n*(h*h+2*h*q.high+q.err^2))
    (m*(h*h-2*h*(-p.low))-2*n*(h*h+h*q.high)) ((n-m)*h*h) s

def boxCap (p q : Node) (s l r A B k : Rat) :=
  let z := A+(B-A)*s+k*upper p q s
  let g := B-A+k*upperSlope p q s
  max (z+g*(l-s)) (z+g*(r-s))

/-- One signed displacement contributes at most this much slack. -/
theorem sideGap (a b e x h t : Rat) (hx : a ≤ x ∧ x ≤ b)
    (he : e = max (-a) b) (hh : 0 ≤ h) (ht : 0 ≤ t ∧ t ≤ 1) :
    (1-t)*((h*t)^2+2*h*t*b+e^2-(h*t+x)^2) ≤ (b-a)*(2*e+h/2) := by
  have he0 : 0 ≤ e := by grind
  have hs : e^2-x^2 ≤ (b-a)*(2*e) := by
    have d₁ := diffSq x b
    have d₂ := diffSq x a
    have l := Rat.mul_nonneg (show 0 ≤ x-a by grind) he0
    have r := Rat.mul_nonneg (show 0 ≤ b-x by grind) he0
    by_cases hb : e = b
    · rw [hb] at l ⊢
      grind
    · have ha : e = -a := by grind
      rw [ha] at r ⊢
      grind
  have hw := Rat.mul_le_mul_of_nonneg_left hs (show 0 ≤ 1-t by grind)
  have drop := Rat.mul_nonneg ht.1 (Rat.mul_nonneg (show 0 ≤ b-a by grind) he0)
  have cross := Rat.mul_le_mul_of_nonneg_right
    (show t*(1-t) ≤ 1/4 by have := diffSq t (1/2); grind)
    (Rat.mul_nonneg hh (show 0 ≤ b-x by grind))
  have extra := Rat.mul_nonneg hh (show 0 ≤ x-a by grind)
  grind

def gapBound (p q : Node) :=
  p.weight / denom p q * ((p.high-p.low)*(2*p.err+width p q/2)) +
  q.weight / denom p q * ((q.high-q.low)*(2*q.err+width p q/2))

theorem verticalGap (p q : Node) (x y s : Rat)
    (hx : p.low ≤ x ∧ x ≤ p.high) (hy : q.low ≤ y ∧ y ≤ q.high)
    (hs : 0 ≤ s ∧ s ≤ 1) (hh : 0 ≤ width p q)
    (hm : 0 ≤ p.weight / denom p q) (hn : 0 ≤ q.weight / denom p q) :
    upper p q s - penalty p q x y s ≤ gapBound p q := by
  have l := Rat.mul_le_mul_of_nonneg_left
    (sideGap (-p.high) (-p.low) p.err (-x) _ s (by grind)
      (by unfold Node.err; grind) hh hs) hm
  have r := Rat.mul_le_mul_of_nonneg_left
    (sideGap _ _ q.err y _ (1-s) hy rfl hh (by grind)) hn
  unfold upper penalty gapBound
  grind

def residual (p q : Node) (s l r A B k : Rat) :=
  let g := B-A+k*upperSlope p q s
  max (g*(l-s)) (g*(r-s))

theorem capWidth (p q : Node) (x y s l r A B k : Rat)
    (hk : 0 ≤ k) (hv : upper p q s - penalty p q x y s ≤ gapBound p q)
    (hg : gapBound p q + 1/2^47 ≤ 143/10^12)
    (hr : residual p q s l r A B k ≤ k*(1/2^47)) :
    boxCap p q s l r A B k ≤ A+(B-A)*s+k*penalty p q x y s+k*(143/10^12) := by
  have h : upper p q s - penalty p q x y s + 1/2^47 ≤ 143/10^12 := by grind
  have := Rat.mul_le_mul_of_nonneg_left h hk
  unfold boxCap
  unfold residual at hr
  grind

/-- Any competitor at least as good as the contact lies nearby. -/
theorem contactRadius (s t k v w : Rat) (hk : 0 < k) (h : w ≤ v)
    (acc : v+k*(9/10)*(t-s)^2 ≤ w+k*(143/10^12)) :
    s-1261/10^8 < t ∧ t < s+1261/10^8 := by
  have bound : (9/10)*(t-s)^2 ≤ 143/10^12 := by
    apply Classical.byContradiction
    intro hn
    have := Rat.mul_pos hk (show 0 < (9/10)*(t-s)^2-143/10^12 by grind)
    grind
  exact locate 0 s t (143/10^12) 0 (1261/10^8) (by grind)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- On the decreasing derivative branch, a square-root enclosure
can be checked without adjoining the algebraic stationary point. -/
theorem peakDiscriminant (b c d t : Rat) :
    3*d*slope b c d t = (c+3*d*t)^2 - (c^2-3*d*b) := by
  unfold slope
  grind

/-- Cancel the two tangent slopes to cap the entire concave piece,
including points outside the stationary bracket. -/
theorem peakCrossing (a b c d u v t E : Rat)
    (cu : c+d*(t+2*u) ≤ 0) (cv : c+d*(t+2*v) ≤ 0)
    (hu : 0 < slope b c d u) (hv : slope b c d v < 0)
    (cap : slope b c d u * power a b c d v -
      slope b c d v * (power a b c d u + (v-u)*slope b c d u) ≤
      (slope b c d u - slope b c d v)*E) :
    power a b c d t ≤ E := by
  have support (s : Rat) (hs : c+d*(t+2*s) ≤ 0) :
      power a b c d t ≤ power a b c d s + (t-s)*slope b c d s := by
    have := Rat.mul_le_mul_of_nonneg_right hs (diffSq t s)
    unfold power slope at *
    grind
  have := Rat.mul_le_mul_of_nonneg_left (support v cv) (Rat.le_of_lt hu)
  have := Rat.mul_le_mul_of_nonneg_left (support u cu)
    (show 0 ≤ -slope b c d v by grind)
  apply Classical.byContradiction
  intro h
  have := Rat.mul_lt_mul_of_pos_left (show E < power a b c d t by grind)
    (show 0 < slope b c d u - slope b c d v by grind)
  grind

/-- Completing the Taylor square bounds the whole concave piece. -/
theorem residualCap (a b c d s t K : Rat) (hk : 0 < K)
    (curv : c+d*(t+2*s) ≤ -K) :
    4*K*(power a b c d t - power a b c d s) ≤ (slope b c d s)^2 := by
  have rem : power a b c d t - power a b c d s ≤
      (t-s)*slope b c d s - K*(t-s)^2 := by
    have := Rat.mul_le_mul_of_nonneg_right curv (diffSq t s)
    unfold power slope at *
    grind
  have := Rat.mul_le_mul_of_nonneg_right rem (show 0 ≤ K by grind)
  have := diffSq (slope b c d s) (2*K*(t-s))
  grind

end BlochFresh

namespace BlochFresh

def bisect (g : Rat → Rat) : Nat → Rat → Rat → Rat
  | 0, u, v => (u+v)/2
  | n+1, u, v =>
    let m := (u+v)/2
    if 0 < g m then bisect g n m v else bisect g n u m

theorem bracket (g : Rat → Rat) (n : Nat) (l r : Rat)
    (hl : 0 ≤ l) (hr : r ≤ 1) (hlr : l ≤ r)
    (gl : 0 ≤ g l) (gr : g r ≤ 0) :
    ∃ u v : Rat, l ≤ u ∧ u ≤ v ∧ v ≤ r ∧ 0 ≤ g u ∧ g v ≤ 0 ∧
      bisect g n l r = (u+v)/2 ∧ (v-u)*2^n = r-l := by
  induction n generalizing l r with
  | zero => exact ⟨l,r,by grind [bisect]⟩
  | succ n ih =>
    rw [bisect, Rat.pow_succ]
    dsimp only
    split
    · obtain ⟨u,v,h⟩ := ih ((l+r)/2) r (by grind) hr (by grind) (by grind) gr
      exact ⟨u,v,by grind⟩
    · obtain ⟨u,v,h⟩ := ih l ((l+r)/2) hl (by grind) (by grind) gl (by grind)
      exact ⟨u,v,by grind⟩

theorem dropBound (b c d x y : Rat) (hx : 0 ≤ x) (hy : y ≤ 1) (h : x ≤ y)
    (hc : -2 ≤ c ∧ -2 ≤ c+3*d) :
    (b+2*c*x+3*d*x^2)-(b+2*c*y+3*d*y^2) ≤ 4*(y-x) := by
  have h₁ := Rat.mul_le_mul_of_nonneg_right hc.1 (show 0 ≤ 2-x-y by grind)
  have h₂ := Rat.mul_le_mul_of_nonneg_right hc.2 (show 0 ≤ x+y by grind)
  have h₃ := Rat.mul_le_mul_of_nonneg_right
    (show -4 ≤ 2*c+3*d*(x+y) by grind) (show 0 ≤ y-x by grind)
  grind

def search (n : Nat) (g : Rat → Rat) (l r : Rat) :=
  if g l ≤ 0 then l else if 0 ≤ g r then r else bisect g n l r

theorem searchCases (n : Nat) (hn : (2:Rat)^n = 281474976710656) (g : Rat → Rat) (l r k : Rat)
    (hl : 0 ≤ l) (hr : r ≤ 1) (hlr : l ≤ r) (hk : 0 ≤ k)
    (hd : ∀ x y : Rat, 0 ≤ x → y ≤ 1 → x ≤ y → g x-g y ≤ k*(4*(y-x))) :
    let s := search n g l r
    (l ≤ s ∧ s ≤ r) ∧ ((s = l ∧ g s ≤ 0) ∨ (s = r ∧ 0 ≤ g s) ∨
      (-g s ≤ k*(1/2^47) ∧ g s ≤ k*(1/2^47))) := by
  unfold search
  split
  · grind
  split
  · grind
  obtain ⟨u,v,hu,huv,hv,gu,gv,hs,hw⟩ := bracket g n l r hl hr hlr (by grind) (by grind)
  rw [hn] at hw
  let s := (u+v)/2
  have h₁ := hd u s (by grind) (by unfold s; grind) (by unfold s; grind)
  have h₂ := hd s v (by unfold s; grind) (by grind) (by unfold s; grind)
  have hw' := Rat.mul_le_mul_of_nonneg_left
    (show 2*(v-u) ≤ 1/2^47 by grind) hk
  have ha : -g s ≤ k*(1/2^47) := by unfold s at *; grind
  have hb : g s ≤ k*(1/2^47) := by unfold s at *; grind
  rw [hs]
  exact ⟨by grind, Or.inr (Or.inr ⟨ha,hb⟩)⟩

theorem searchSpec (n : Nat) (hn : (2:Rat)^n = 281474976710656) (g : Rat → Rat) (l r k : Rat)
    (hl : 0 ≤ l) (hr : r ≤ 1) (hlr : l ≤ r) (hk : 0 ≤ k)
    (hd : ∀ x y : Rat, 0 ≤ x → y ≤ 1 → x ≤ y → g x-g y ≤ k*(4*(y-x))) :
    let s := search n g l r
    (l ≤ s ∧ s ≤ r) ∧ max (g s*(l-s)) (g s*(r-s)) ≤ k*(1/2^47) := by
  have hp := Rat.mul_le_mul_of_nonneg_left (show (0 : Rat) ≤ 1/2^47 by decide +kernel) hk
  let s := search n g l r
  obtain ⟨hs,h⟩ := searchCases n hn g l r k hl hr hlr hk hd
  rcases h with h | h | ⟨ha,hb⟩
  · have := Rat.mul_le_mul_of_nonneg_right h.2 (show 0 ≤ r-l by grind)
    grind
  · have := Rat.mul_le_mul_of_nonneg_left (show l-r ≤ 0 by grind) h.2
    grind
  have sl : 0 ≤ s-l ∧ s-l ≤ 1 := by grind
  have sr : 0 ≤ r-s ∧ r-s ≤ 1 := by grind
  have a := Rat.mul_le_mul_of_nonneg_right ha sl.1
  have b := Rat.mul_le_mul_of_nonneg_right hb sr.1
  have c := Rat.mul_le_mul_of_nonneg_left sl.2 (show 0 ≤ k*(1/2^47) by grind)
  have d := Rat.mul_le_mul_of_nonneg_left sr.2 (show 0 ≤ k*(1/2^47) by grind)
  grind

theorem cubicSearch (b c d l r A B k : Rat) (hl : 0 ≤ l) (hr : r ≤ 1)
    (hlr : l ≤ r) (hk : 0 ≤ k) (hc : -2 ≤ c ∧ -2 ≤ c+3*d) :
    let g := fun t => B-A+k*(b+2*c*t+3*d*t^2)
    let s := search 48 g l r
    (l ≤ s ∧ s ≤ r) ∧ max (g s*(l-s)) (g s*(r-s)) ≤ k*(1/2^47) := by
  intro g
  apply searchSpec 48 (by decide +kernel) g l r k hl hr hlr hk
  intro x y hx hy h
  have := Rat.mul_le_mul_of_nonneg_left (dropBound b c d x y hx hy h hc) hk
  unfold g
  grind

end BlochFresh

namespace BlochFresh

def defect (p q : Node) (x y z : Rat) := upper p q z - penalty p q x y z

theorem defectChange (p q : Node) (x y s t D : Rat)
    (hs : 0 ≤ s ∧ s ≤ 1) (ht : 0 ≤ t ∧ t ≤ 1)
    (hd : t-s ≤ D ∧ s-t ≤ D)
    (bound : ∀ z, 0 ≤ z → z ≤ 1 → 0 ≤ defect p q x y z ∧ defect p q x y z ≤ gapBound p q) :
    defect p q x y s - defect p q x y t ≤ 4*gapBound p q*D := by
  let f := defect p q x y
  let a := 4*f (1/2)-3*f 0-f 1
  let b := f 0+3*f 1-4*f (1/2)
  let m := (s+t)/2
  have id : f s-f t = ((1-m)*a+m*b)*(s-t) := by
    unfold a b m f defect upper penalty
    grind
  have h0 := bound 0 (by decide +kernel) (by decide +kernel)
  have h1 := bound 1 (by decide +kernel) (by decide +kernel)
  have h2 := bound (1/2) (by decide +kernel) (by decide +kernel)
  let G := 4*gapBound p q
  have ha : -G ≤ a ∧ a ≤ G := by unfold G a f; grind
  have hb : -G ≤ b ∧ b ≤ G := by unfold G b f; grind
  have hm : 0 ≤ m ∧ 0 ≤ 1-m := by unfold m; grind
  have l := Rat.mul_le_mul_of_nonneg_left ha.1 hm.2
  have r := Rat.mul_le_mul_of_nonneg_left hb.1 hm.1
  have u := Rat.mul_le_mul_of_nonneg_left ha.2 hm.2
  have v := Rat.mul_le_mul_of_nonneg_left hb.2 hm.1
  have hG : 0 ≤ G := by unfold G; grind
  change f s-f t ≤ G*D
  rw [id]
  by_cases h : 0 ≤ s-t
  · have := Rat.mul_le_mul_of_nonneg_right (show (1-m)*a+m*b ≤ G by grind) h
    have := Rat.mul_le_mul_of_nonneg_left hd.2 hG
    grind
  · have := Rat.mul_le_mul_of_nonneg_right (show -G ≤ (1-m)*a+m*b by grind)
      (show 0 ≤ t-s by grind)
    have := Rat.mul_le_mul_of_nonneg_left hd.1 hG
    grind

/-- Removing the exact gradient allows any feasible trial point. -/
theorem trialProfile (p q : Node) (x y a b c d l r A B k s t : Rat)
    (hx : p.low ≤ x ∧ x ≤ p.high) (hy : q.low ≤ y ∧ y ≤ q.high)
    (hk : 0 ≤ k) (hl : 0 ≤ l) (hr : r ≤ 1) (ht : l ≤ t ∧ t ≤ r)
    (hh : 0 ≤ width p q) (hm : 0 ≤ p.weight / denom p q)
    (hn : 0 ≤ q.weight / denom p q)
    (he : ∀ z, upper p q z = power a b c d z)
    (hs : l ≤ s ∧ s ≤ r) (hu : c ≤ -(9/10) ∧ c+3*d ≤ -(9/10)) :
    let g := B-A+k*slope b c d s
    let D := max (s-t) (t-s)
    A+(B-A)*t+k*penalty p q x y t - g*t + D*(k*(9/10)*D-k*(4*gapBound p q)) ≤
      A+(B-A)*s+k*penalty p q x y s - g*s := by
  intro g D
  have hk0 := hk
  have hsu : 0 ≤ s ∧ s ≤ 1 := by grind
  have htu : 0 ≤ t ∧ t ≤ 1 := by grind
  have hd : t-s ≤ D ∧ s-t ≤ D := by unfold D; grind
  have changeBound := defectChange p q x y s t D hsu htu hd (by
    intro z hz hz'
    exact ⟨by unfold defect; have := majorize p q x y z hx hy hz hz' hh hm hn; grind,
      verticalGap p q x y z hx hy ⟨hz,hz'⟩ hh hm hn⟩)
  have err := Rat.mul_le_mul_of_nonneg_left changeBound hk0
  unfold defect at err
  rw [he s, he t] at err
  have tan := pricedLine a b c d (power a b c d t) t s A B k
    (by grind) hk0 htu hsu hu
  dsimp only at tan
  unfold g
  have sq : D^2 = (t-s)^2 := by unfold D; grind
  rw [← sq] at tan
  grind

-- A vertex or a supporting endpoint certifies the whole one-sided gain.
theorem contactProfile (p q : Node) (x y a b c d l r A B k t : Rat)
    (hx : p.low ≤ x ∧ x ≤ p.high) (hy : q.low ≤ y ∧ y ≤ q.high)
    (hk : 0 ≤ k) (hl : 0 ≤ l) (hr : r ≤ 1) (ht : l ≤ t ∧ t ≤ r)
    (hh : 0 ≤ width p q) (hm : 0 ≤ p.weight / denom p q)
    (hn : 0 ≤ q.weight / denom p q)
    (he : ∀ z, upper p q z = power a b c d z)
    (hc : -2 ≤ c ∧ -2 ≤ c+3*d) (hu : c ≤ -(9/10) ∧ c+3*d ≤ -(9/10)) :
    let g := fun z => B-A+k*slope b c d z
    let s := search 48 g l r
    let D := max (s-t) (t-s)
    A+(B-A)*t+k*penalty p q x y t + k*D*((9/10)*D-(4*gapBound p q+1/2^47)) ≤
      A+(B-A)*s+k*penalty p q x y s := by
  intro g s D
  have hk0 : 0 ≤ k := by grind
  have drop : ∀ u v, 0 ≤ u → v ≤ 1 → u ≤ v → g u-g v ≤ k*(4*(v-u)) := by
    intro u v h₁ h₂ h
    have := Rat.mul_le_mul_of_nonneg_left (dropBound b c d u v h₁ h₂ h hc) hk0
    unfold g slope
    grind
  obtain ⟨hs,hcase⟩ := searchCases 48 (by decide +kernel) g l r k hl hr
    (Rat.le_trans ht.1 ht.2) hk0 drop
  change l ≤ s ∧ s ≤ r at hs
  change (s = l ∧ g s ≤ 0) ∨ (s = r ∧ 0 ≤ g s) ∨
      (-g s ≤ k*(1/2^47) ∧ g s ≤ k*(1/2^47)) at hcase
  clear_value s
  clear drop
  have hsu : 0 ≤ s ∧ s ≤ 1 := by grind
  have htu : 0 ≤ t ∧ t ≤ 1 := by grind
  have hd : t-s ≤ D ∧ s-t ≤ D := by unfold D; grind
  have line : g s*(t-s) ≤ k*(1/2^47)*D := by
    have pos : 0 ≤ k*(1/2^47) := by grind
    have zero := Rat.mul_nonneg pos (show 0 ≤ D by grind)
    rcases hcase with h | h | h
    · have := Rat.mul_le_mul_of_nonneg_right h.2 (show 0 ≤ t-s by grind)
      grind
    · have := Rat.mul_nonneg h.2 (show 0 ≤ s-t by grind)
      grind
    · by_cases ht' : s ≤ t
      · have := Rat.mul_le_mul_of_nonneg_right h.2 (show 0 ≤ t-s by grind)
        have := Rat.mul_le_mul_of_nonneg_left hd.1 pos
        grind
      · have := Rat.mul_le_mul_of_nonneg_right h.1 (show 0 ≤ s-t by grind)
        have := Rat.mul_le_mul_of_nonneg_left hd.2 pos
        grind
  have changeBound := defectChange p q x y s t D hsu htu hd (by
    intro z hz hz'
    exact ⟨by unfold defect; have := majorize p q x y z hx hy hz hz' hh hm hn; grind,
      verticalGap p q x y z hx hy ⟨hz,hz'⟩ hh hm hn⟩)
  have err := Rat.mul_le_mul_of_nonneg_left changeBound hk0
  unfold defect at err
  rw [he s, he t] at err
  have tan := pricedLine a b c d (power a b c d t) t s A B k
    (by grind) hk0 htu hsu hu
  dsimp only at tan
  unfold g at line
  have sq : D^2 = (t-s)^2 := by unfold D; grind
  rw [← sq] at tan
  grind

-- A vertex or a supporting endpoint certifies the whole one-sided gain.
def SupportsGain (a K w z : Rat) : Prop :=
  (z = 0 ∧ a ≤ 0) ∨ a = 2*K*z ∨ (z = w ∧ 2*K*w ≤ a)

theorem gainCap (a K w z d : Rat) (hd : 0 ≤ d ∧ d ≤ w)
    (hz : SupportsGain a K w z) :
    d*(a-K*d) + K*(d-z)^2 ≤ z*(a-K*z) := by
  have h : 0 ≤ (2*K*z-a)*(d-z) := by
    rcases hz with h | h | h
    · rw [h.1]
      exact Rat.mul_nonneg (by grind) (by grind)
    · rw [← h]
      grind
    · rw [h.1]
      have := Rat.mul_nonneg (show 0 ≤ a-2*K*w by grind) (show 0 ≤ w-d by grind)
      grind
  grind

-- V and W are the original objective at t and s. A common price
-- translation cancels, leaving only the change δ in price slope.
theorem reprice (V W s t l r K E δ lo hi u v M : Rat)
    (hk : 0 ≤ K) (ht : l ≤ t ∧ t ≤ r) (hδ : lo ≤ δ ∧ δ ≤ hi)
    (profile : V + max (s-t) (t-s)*(K*max (s-t) (t-s)-E) ≤ W)
    (left : SupportsGain (E-lo) K (s-l) u)
    (right : SupportsGain (E+hi) K (r-s) v)
    (hu : u*(E-lo-K*u) ≤ M) (hv : v*(E+hi-K*v) ≤ M) :
    V + δ*t ≤ W + δ*s + M := by
  by_cases h : t ≤ s
  · rw [show max (s-t) (t-s) = s-t by grind] at profile
    have := gainCap _ _ _ _ (s-t) (by grind) left
    have := Rat.mul_nonneg hk (diffSq (s-t) u)
    have := Rat.mul_nonneg (show 0 ≤ δ-lo by grind) (show 0 ≤ s-t by grind)
    grind
  · rw [show max (s-t) (t-s) = t-s by grind] at profile
    have := gainCap _ _ _ _ (t-s) (by grind) right
    have := Rat.mul_nonneg hk (diffSq (t-s) v)
    have := Rat.mul_nonneg (show 0 ≤ hi-δ by grind) (show 0 ≤ t-s by grind)
    grind


/-- Exact gradient residual after a projected or unprojected displacement. -/
theorem trialStep (b c d k price s z : Rat) :
    price+k*slope b c d (s+z) =
      price+k*slope b c d s + k*z*(2*c+6*d*s+3*d*z) := by
  unfold slope
  grind

/-- Restore the subtracted gradient in trialProfile using clipped gains. -/
theorem trialCap (V W s t l r K E g u v M : Rat)
    (hk : 0 ≤ K) (ht : l ≤ t ∧ t ≤ r)
    (profile : V-g*t + max (s-t) (t-s)*(K*max (s-t) (t-s)-E) ≤ W-g*s)
    (left : SupportsGain (E-g) K (s-l) u)
    (right : SupportsGain (E+g) K (r-s) v)
    (hu : u*(E-g-K*u) ≤ M) (hv : v*(E+g-K*v) ≤ M) :
    V ≤ W + M := by
  have := reprice _ _ s t l r K E g g g u v M hk ht (by grind) profile left right hu hv
  grind

theorem regretSquare (D E k : Rat) (hd : 0 ≤ D) (hk : 0 ≤ k)
    (he : E < (9/10)*(636/10^12)) :
    -(k*(910116/10^25)) ≤ k*D*((9/10)*D-E) := by
  have := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt he) (Rat.mul_nonneg hk hd)
  have := Rat.mul_nonneg hk (diffSq D (318/10^12))
  grind

theorem contactRegret (p q : Node) (x y a b c d l r A B k t : Rat)
    (hx : p.low ≤ x ∧ x ≤ p.high) (hy : q.low ≤ y ∧ y ≤ q.high)
    (hk : 0 ≤ k) (hl : 0 ≤ l) (hr : r ≤ 1) (ht : l ≤ t ∧ t ≤ r)
    (hh : 0 ≤ width p q) (hm : 0 ≤ p.weight / denom p q)
    (hn : 0 ≤ q.weight / denom p q)
    (he : ∀ z, upper p q z = power a b c d z)
    (hc : -2 ≤ c ∧ -2 ≤ c+3*d) (hu : c ≤ -(9/10) ∧ c+3*d ≤ -(9/10))
    (hg : 4*gapBound p q + 1/2^47 < (9/10)*(636/10^12)) :
    let g := fun z => B-A+k*slope b c d z
    let s := search 48 g l r
    A+(B-A)*t+k*penalty p q x y t ≤ A+(B-A)*s+k*penalty p q x y s+k*(910116/10^25) := by
  intro g s
  let D := max (s-t) (t-s)
  have prof := contactProfile p q x y a b c d l r A B k t hx hy hk hl hr ht hh hm hn he hc hu
  have h := regretSquare D _ k (by unfold D; grind) hk hg
  have hp : A+(B-A)*t+k*penalty p q x y t + k*D*((9/10)*D-(4*gapBound p q+1/2^47)) ≤
      A+(B-A)*s+k*penalty p q x y s := prof
  grind

theorem sharpContact (p q : Node) (x y a b c d l r A B k t : Rat)
    (hx : p.low ≤ x ∧ x ≤ p.high) (hy : q.low ≤ y ∧ y ≤ q.high)
    (hk : 0 < k) (hl : 0 ≤ l) (hr : r ≤ 1) (ht : l ≤ t ∧ t ≤ r)
    (hh : 0 ≤ width p q) (hm : 0 ≤ p.weight / denom p q)
    (hn : 0 ≤ q.weight / denom p q)
    (he : ∀ z, upper p q z = power a b c d z)
    (hc : -2 ≤ c ∧ -2 ≤ c+3*d) (hu : c ≤ -(9/10) ∧ c+3*d ≤ -(9/10))
    (hg : 4*gapBound p q + 1/2^47 < (9/10)*(636/10^12)) :
    let g := fun z => B-A+k*slope b c d z
    let s := search 48 g l r
    A+(B-A)*s+k*penalty p q x y s ≤ A+(B-A)*t+k*penalty p q x y t →
      s-636/10^12 < t ∧ t < s+636/10^12 := by
  intro g s hw
  have hk0 : 0 ≤ k := by grind
  let D := max (s-t) (t-s)
  have prof := contactProfile p q x y a b c d l r A B k t hx hy hk0 hl hr ht hh hm hn he hc hu
  have loss : k*D*((9/10)*D-(4*gapBound p q+1/2^47)) ≤ 0 := by
    have hp : A+(B-A)*t+k*penalty p q x y t + k*D*((9/10)*D-(4*gapBound p q+1/2^47)) ≤
        A+(B-A)*s+k*penalty p q x y s := prof
    grind
  have hd : t-s ≤ D ∧ s-t ≤ D := by unfold D; grind
  by_cases h : D < 636/10^12
  · grind
  · have := Rat.mul_pos (Rat.mul_pos hk (show 0 < D by grind))
      (show 0 < (9/10)*D-(4*gapBound p q+1/2^47) by grind)
    grind

/-- Bootstrap midpoint surplus at an approximate maximum on a rational box. -/
theorem dyadicGrowth (f : Rat → Rat) (l r t K ε : Rat)
    (ht : l ≤ t ∧ t ≤ r)
    (mid : ∀ u, l ≤ u ∧ u ≤ r →
      2*(f t+f u)+K*(t-u)^2 ≤ 4*f ((t+u)/2))
    (near : ∀ u, l ≤ u ∧ u ≤ r → f u ≤ f t+ε)
    (n : Nat) (u : Rat) (hu : l ≤ u ∧ u ≤ r) :
    f u + K*(1-(1/2)^n)*(t-u)^2 ≤ f t + 2^n*ε := by
  induction n generalizing u with
  | zero => have := near u hu; grind
  | succ n ih =>
    have h := ih ((t+u)/2) (by grind)
    have m := mid u hu
    rw [Rat.pow_succ, Rat.pow_succ (2 : Rat) n]
    grind

/-- Two upper certificates at a single weighted test point suffice. -/
theorem weightedRadius (f : Rat → Rat) (s t j K R E : Rat)
    (hj : 0 ≤ j ∧ j ≤ 1)
    (mix : (1-j)*f t+j*f s+K*j*(1-j)*(t-s)^2 ≤ f ((1-j)*t+j*s))
    (near : f ((1-j)*t+j*s) ≤ f t+E)
    (regret : f ((1-j)*t+j*s) ≤ f s+R) :
    K*j*(1-j)*(t-s)^2 ≤ (1-j)*E+j*R := by
  have := Rat.mul_le_mul_of_nonneg_left near (show 0 ≤ 1-j by grind)
  have := Rat.mul_le_mul_of_nonneg_left regret hj.1
  grind

-- A finite rational witness replaces the limit at weight zero.
theorem exactGrowth (D G : Rat) (hg : 0 ≤ G)
    (test : ∀ j : Rat, 0 ≤ j ∧ j ≤ 1 → j*(1-j)*D ≤ j*G) :
    D ≤ G := by
  by_cases h : D ≤ G
  · exact h
  let j := (D-G)/(2*D)
  have eq : j*(2*D) = D-G := Rat.div_mul_cancel (by grind)
  have pos : 0 < j := by
    by_cases a : 0 < j
    · exact a
    have := Rat.mul_le_mul_of_nonneg_left (show j ≤ 0 by grind) (show 0 ≤ D by grind)
    grind
  have small : j ≤ 1 := by
    by_cases a : j ≤ 1
    · exact a
    have := Rat.mul_pos (show 0 < j-1 by grind) (show 0 < D by grind)
    grind
  have := test j ⟨by grind, small⟩
  have gap := Rat.mul_pos pos (show 0 < (1-j)*D-G by grind)
  grind

theorem priceMotion (f : Rat → Rat) (K a b s t : Rat)
    (mix : ∀ j : Rat, 0 ≤ j ∧ j ≤ 1 →
      (1-j)*f s+j*f t+K*j*(1-j)*(t-s)^2 ≤ f ((1-j)*s+j*t))
    (left : ∀ j : Rat, 0 ≤ j ∧ j ≤ 1 →
      f ((1-j)*s+j*t)+a*((1-j)*s+j*t) ≤ f s+a*s)
    (right : ∀ j : Rat, 0 ≤ j ∧ j ≤ 1 →
      f ((1-j)*s+j*t)+b*((1-j)*s+j*t) ≤ f t+b*t) :
    2*K*(t-s)^2 ≤ (b-a)*(t-s) := by
  have L := left 1 (by decide +kernel)
  have R := right 0 (by decide +kernel)
  have h1 : K*(t-s)^2 ≤ f s+a*s-(f t+a*t) := by
    apply exactGrowth _ _ (by grind)
    intro j hj
    have := mix j hj
    have := left j hj
    grind
  have h2 : K*(t-s)^2 ≤ f t+b*t-(f s+b*s) := by
    apply exactGrowth _ _ (by grind)
    intro j hj
    have := mix (1-j) (by grind)
    have := right (1-j) (by grind)
    grind
  grind

theorem approxGrowth (K d r G : Rat) (hd : 0 < d) (hr : 0 ≤ r) (hs : r ≤ d)
    (test : ∀ j : Rat, 0 ≤ j ∧ j ≤ 1 →
      K*j*(1-j)*d^2 ≤ j*G + K*r^2) :
    K*d*(d-2*r) ≤ G := by
  by_cases zero : r = 0
  · subst r
    have one := test 1 (by decide +kernel)
    have h : K*d^2 ≤ G := by
      apply exactGrowth _ _ (by grind)
      intro j hj
      have := test j hj
      grind
    grind
  let j := r/d
  have eq : j*d = r := Rat.div_mul_cancel (by grind)
  have pos : 0 < j := by
    by_cases h : 0 < j
    · exact h
    have := Rat.mul_le_mul_of_nonneg_left (show j ≤ 0 by grind) (show 0 ≤ d by grind)
    grind
  have small : j ≤ 1 := by
    by_cases h : j ≤ 1
    · exact h
    have := Rat.mul_pos (show 0 < j-1 by grind) hd
    grind
  have h := test j ⟨by grind, small⟩
  rw [← eq] at h
  by_cases ok : K*d*(d-2*r) ≤ G
  · exact ok
  have bad := Rat.mul_pos pos (show 0 < K*d*(d-2*r)-G by grind)
  rw [← eq] at bad
  grind

-- Orient by position, allowing either order of prices.
theorem secantMotion (f g : Rat → Rat) (K a b L s t u v : Rat)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (mix : ∀ j : Rat, 0 ≤ j ∧ j ≤ 1 →
      (1-j)*f s+j*f t+K*j*(1-j)*(t-s)^2 ≤ f ((1-j)*s+j*t))
    (left : ∀ j : Rat, 0 ≤ j ∧ j ≤ 1 →
      f ((1-j)*s+j*t)+a*((1-j)*s+j*t) ≤ f s+a*s+K*u^2)
    (other : ∀ j : Rat, 0 ≤ j ∧ j ≤ 1 →
      (1-j)*g s+j*g t+K*j*(1-j)*(t-s)^2 ≤ g ((1-j)*s+j*t))
    (change : g t-g s-(f t-f s) = L*(t-s))
    (right : ∀ j : Rat, 0 ≤ j ∧ j ≤ 1 →
      g ((1-j)*s+j*t)+b*((1-j)*s+j*t) ≤ g t+b*t+K*v^2) :
    t-s ≤ u+v ∨ 2*K*(t-s-u-v) ≤ b-a+L := by
  by_cases close : t-s ≤ u+v
  · exact Or.inl close
  right
  have hd : 0 < t-s := by grind
  have hLeft : K*(t-s)*(t-s-2*u) ≤ f s+a*s-(f t+a*t) := by
    apply approxGrowth _ _ _ _ hd hu (by grind)
    intro j hj
    have := mix j hj
    have := left j hj
    grind
  have R : K*(t-s)*(t-s-2*v) ≤ g t+b*t-(g s+b*s) := by
    apply approxGrowth _ _ _ _ hd hv (by grind)
    intro j hj
    have := other (1-j) (by grind)
    have := right (1-j) (by grind)
    grind
  by_cases ok : 2*K*(t-s-u-v) ≤ b-a+L
  · exact ok
  have := Rat.mul_pos hd (show 0 < 2*K*(t-s-u-v)-(b-a+L) by grind)
  grind


theorem approxMotion (f : Rat → Rat) (K a b s t u v : Rat)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (mix : ∀ j : Rat, 0 ≤ j ∧ j ≤ 1 →
      (1-j)*f s+j*f t+K*j*(1-j)*(t-s)^2 ≤ f ((1-j)*s+j*t))
    (left : ∀ j : Rat, 0 ≤ j ∧ j ≤ 1 →
      f ((1-j)*s+j*t)+a*((1-j)*s+j*t) ≤ f s+a*s+K*u^2)
    (right : ∀ j : Rat, 0 ≤ j ∧ j ≤ 1 →
      f ((1-j)*s+j*t)+b*((1-j)*s+j*t) ≤ f t+b*t+K*v^2) :
    t-s ≤ u+v ∨ 2*K*(t-s-u-v) ≤ b-a := by
  have := secantMotion f f K a b 0 s t u v hu hv mix left mix (by grind) right
  grind

-- The change of penalty is quadratic even though each penalty is cubic.
theorem offsetSecant (p q : Node) (x y X Y s t : Rat) :
    penalty p q X Y t - penalty p q X Y s -
      (penalty p q x y t - penalty p q x y s) =
    (q.weight / denom p q * (Y^2-y^2) - p.weight / denom p q * (X^2-x^2) +
      2*width p q*(q.weight / denom p q*(Y-y)-p.weight / denom p q*(X-x))*
        (1-s-t))*(t-s) := by
  unfold penalty
  grind

theorem solveMotion (K A B s t u v : Rat)
    (pos : 0 < 2*K+B)
    (h : t-s ≤ u+v ∨ 2*K*(t-s-u-v) ≤ A+B*(1-s-t)) :
    t-s ≤ u+v ∨ t-s ≤ (A+B*(1-2*s)+2*K*(u+v))/(2*K+B) := by
  rcases h with small | large
  · exact Or.inl small
  right
  let w := (A+B*(1-2*s)+2*K*(u+v))/(2*K+B)
  have eq : w*(2*K+B) = A+B*(1-2*s)+2*K*(u+v) := Rat.div_mul_cancel (by grind)
  by_cases ok : t-s ≤ w
  · exact ok
  have := Rat.mul_pos pos (show 0 < t-s-w by grind)
  grind

-- The shifted square can have an interior minimum in the offset box.
def nearest (a b : Rat) := min b (max a 0)
def farthest (a b : Rat) := if a+b ≤ 0 then a else b

theorem squareRange (a b z : Rat) (hz : a ≤ z ∧ z ≤ b) :
    (a ≤ nearest a b ∧ nearest a b ≤ b) ∧
    (a ≤ farthest a b ∧ farthest a b ≤ b) ∧
    (nearest a b)^2 ≤ z^2 ∧ z^2 ≤ (farthest a b)^2 := by
  have := diffSq z 0
  have low : 0 ≤ a → a^2 ≤ z^2 := by
    intro h
    have := Rat.mul_nonneg (show 0 ≤ z-a by grind) (show 0 ≤ z+a by grind)
    grind
  have high : b ≤ 0 → b^2 ≤ z^2 := by
    intro h
    have := Rat.mul_nonneg (show 0 ≤ b-z by grind) (show 0 ≤ -b-z by grind)
    grind
  have left : a+b ≤ 0 → z^2 ≤ a^2 := by
    intro h
    have := Rat.mul_nonneg (show 0 ≤ z-a by grind) (show 0 ≤ -a-z by grind)
    grind
  have right : 0 ≤ a+b → z^2 ≤ b^2 := by
    intro h
    have := Rat.mul_nonneg (show 0 ≤ b-z by grind) (show 0 ≤ b+z by grind)
    grind
  unfold nearest farthest
  grind

def shiftedSlope (m n h x y s : Rat) :=
  m*((h*(1-s))^2-(x+h*(1-2*s))^2) +
  n*((y+h*(1-2*s))^2-(h*s)^2)

theorem slopeRange (m n h x y s a b c d : Rat)
    (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
    let w := h*(1-2*s)
    shiftedSlope m n h (farthest (a+w) (b+w)-w) (nearest (c+w) (d+w)-w) s ≤
      shiftedSlope m n h x y s ∧
    shiftedSlope m n h x y s ≤
      shiftedSlope m n h (nearest (a+w) (b+w)-w) (farthest (c+w) (d+w)-w) s := by
  intro w
  have X := (squareRange (a+w) (b+w) (x+w) (by grind)).2.2
  have Y := (squareRange (c+w) (d+w) (y+w) (by grind)).2.2
  have := Rat.mul_le_mul_of_nonneg_left X.1 hm
  have := Rat.mul_le_mul_of_nonneg_left X.2 hm
  have := Rat.mul_le_mul_of_nonneg_left Y.1 hn
  have := Rat.mul_le_mul_of_nonneg_left Y.2 hn
  unfold shiftedSlope
  grind

theorem shiftedTaylor (p q : Node) (x y s t : Rat) :
    let m := p.weight / denom p q
    let n := q.weight / denom p q
    let h := width p q
    penalty p q x y t - penalty p q x y s =
      shiftedSlope m n h x y s * (t-s) +
      (t-s)^2 * (m*(h*h+2*h*x)-2*n*(h*h+h*y)+(n-m)*h*h*(t+2*s)) := by
  unfold penalty shiftedSlope
  grind

-- Exclude a strict improvement on the wrong side of a slope test.
theorem slopeBarrier (g G c s t : Rat) (hc : c < 0)
    (gain : 0 ≤ g*(t-s)+(t-s)^2*c) :
    (G ≤ g → 0 ≤ G → s ≤ t) ∧ (g ≤ G → G ≤ 0 → t ≤ s) := by
  have strict : s ≠ t → 0 < g*(t-s) := by
    intro h
    have sq : 0 < (t-s)^2 := by
      by_cases ht : s < t
      · have := Rat.mul_pos (show 0 < t-s by grind) (show 0 < t-s by grind)
        grind
      have := Rat.mul_pos (show 0 < s-t by grind) (show 0 < s-t by grind)
      grind
    have := Rat.mul_pos sq (show 0 < -c by grind)
    grind
  constructor
  · intro h hg
    by_cases ok : s ≤ t
    · exact ok
    have := Rat.mul_nonneg (show 0 ≤ g by grind) (show 0 ≤ s-t by grind)
    grind
  · intro h hg
    by_cases ok : t ≤ s
    · exact ok
    have := Rat.mul_nonneg (show 0 ≤ -g by grind) (show 0 ≤ t-s by grind)
    grind

theorem sharpRadius (f : Rat → Rat) (l r t s k : Rat)
    (hk : 0 < k) (ht : l ≤ t ∧ t ≤ r) (hs : l ≤ s ∧ s ≤ r)
    (mix : ∀ j : Rat, 0 ≤ j ∧ j ≤ 1 →
      (1-j)*f t+j*f s+k*(9/10)*j*(1-j)*(t-s)^2 ≤ f ((1-j)*t+j*s))
    (near : ∀ u, l ≤ u ∧ u ≤ r → f u ≤ f t+k/10^25)
    (regret : ∀ u, l ≤ u ∧ u ≤ r → f u ≤ f s+k*(910116/10^25)) :
    (t-s)^2 ≤ (955/(3*10^12))^2 := by
  have hv : l ≤ (1-1/955)*t+(1/955)*s ∧ (1-1/955)*t+(1/955)*s ≤ r := by grind
  have h := weightedRadius f s t (1/955) (k*(9/10)) _ _ (by decide +kernel)
    (mix _ (by decide +kernel)) (near _ hv) (regret _ hv)
  by_cases a : (t-s)^2 ≤ (955/(3*10^12))^2
  · exact a
  have := Rat.mul_pos hk (show 0 < (t-s)^2-(955/(3*10^12))^2 by grind)
  grind

theorem nearRadius (f : Rat → Rat) (l r t s k : Rat)
    (hk : 0 < k) (ht : l ≤ t ∧ t ≤ r) (hs : l ≤ s ∧ s ≤ r)
    (mid : ∀ u, l ≤ u ∧ u ≤ r →
      2*(f t+f u)+k*(9/10)*(t-u)^2 ≤ 4*f ((t+u)/2))
    (near : ∀ u, l ≤ u ∧ u ≤ r → f u ≤ f t+k/10^25)
    (gain : f t ≤ f s+k*(910116/10^25)) :
    s-319/10^12 < t ∧ t < s+319/10^12 := by
  have h := dyadicGrowth f l r t (k*(9/10)) (k/10^25) ht mid near 8 s hs
  have small : (t-s)^2 < (319/10^12)^2 := by
    by_cases a : (t-s)^2 < (319/10^12)^2
    · exact a
    have := Rat.mul_pos hk
      (show 0 < (9/10)*(255/256)*(t-s)^2-910372/10^25 by grind)
    grind
  by_cases a : 319/10^12 ≤ t-s
  · have := monoSq (319/10^12) _ (by decide +kernel) a
    grind
  by_cases b : 319/10^12 ≤ s-t
  · have := monoSq (319/10^12) _ (by decide +kernel) b
    grind
  grind

/-- A clipped quadratic maximum, certified by the sign at the chosen step. -/
theorem clippedGain (a c z u : Rat) (hc : 0 ≤ c)
    (normal : (a-2*c*z)*(u-z) ≤ 0) :
    u*(a-c*u) ≤ z*(a-c*z) := by
  have := Rat.mul_nonneg hc (diffSq u z)
  grind

/-- Two admissible objectives certify an obstruction for every common contact.
The comparison points need not themselves be maximizers. -/
theorem commonContactLower (F G : Rat → Rat) (l r s v w e : Rat)
    (left : ∀ t, s ≤ t → t ≤ r → F t ≤ F s)
    (right : ∀ t, l ≤ t → t ≤ s → G t ≤ G s)
    (hv : l ≤ v ∧ v ≤ r) (hw : l ≤ w ∧ w ≤ r)
    (lossF : e ≤ F v - F s) (lossG : e ≤ G w - G s) :
    ∀ t, l ≤ t ∧ t ≤ r → ∃ u, l ≤ u ∧ u ≤ r ∧
      (e ≤ F u - F t ∨ e ≤ G u - G t) := by
  intro t ht
  by_cases h : s ≤ t
  · have := left t h ht.2
    exact ⟨v, hv.1, hv.2, Or.inl (by grind)⟩
  · have := right t ht.1 (by grind)
    exact ⟨w, hw.1, hw.2, Or.inr (by grind)⟩

/-- Secant interpolation leaves exactly the quadratic remainder. -/
theorem secantResidual (a b c l r s : Rat)
    (width : l < r)
    (balance : (r-s)*(a+b*l+c*l^2)+(s-l)*(a+b*r+c*r^2) = 0) :
    a+b*s+c*s^2 = c*(s-l)*(s-r) := by
  have h : (r-l)*((a+b*s+c*s^2)-c*(s-l)*(s-r)) = 0 := by grind
  have hn : r-l ≠ 0 := by grind
  grind

/-- Tangent obstruction from a feasible challenger v. -/
theorem contactSupport (a b c d s v t E : Rat)
    (fac : c+d*(t+2*s) ≤ 0)
    (cap : power a b c d v - power a b c d t ≤ E) :
    power a b c d v - power a b c d s + slope b c d s*(s-t) ≤ E := by
  have := Rat.mul_le_mul_of_nonneg_right fac (diffSq t s)
  unfold power slope at *
  grind

/-- The intersection of two supporting half-lines localizes all
contacts with regret at most E, including contacts outside the peak hull. -/
theorem contactWindow (f g p q s t E : Rat)
    (_hp : p < 0) (_hq : 0 < q)
    (left : f+p*(s-t) ≤ E) (right : g+q*(s-t) ≤ E) :
    q*(s-t) ≤ E-g ∧ (-p)*(t-s) ≤ E-f := by
  grind

/-- Slope cancellation also gives a lower bound without any ordering
assumption on the two challenger locations. -/
theorem contactDual (f g p q s t E : Rat)
    (hp : p < 0) (hq : 0 < q)
    (left : f+p*(s-t) ≤ E) (right : g+q*(s-t) ≤ E) :
    q*f-p*g ≤ (q-p)*E := by
  have := Rat.mul_le_mul_of_nonneg_left left (Rat.le_of_lt hq)
  have := Rat.mul_le_mul_of_nonneg_left right (show 0 ≤ -p by grind)
  grind

/-- Difference of two slopes with the same cubic term is affine. -/
theorem affineOrder (b c B C d l r u : Rat)
    (hl : slope b c d l ≤ slope B C d l)
    (hr : slope b c d r ≤ slope B C d r)
    (hu : l ≤ u ∧ u ≤ r) : slope b c d u ≤ slope B C d u := by
  by_cases h : l = r
  · have : u = l := by grind
    grind
  have a := Rat.mul_le_mul_of_nonneg_left hl (show 0 ≤ r-u by grind)
  have z := Rat.mul_le_mul_of_nonneg_left hr (show 0 ≤ u-l by grind)
  have w : (r-l)*slope b c d u ≤ (r-l)*slope B C d u := by
    unfold slope at *
    grind
  by_cases hn : slope b c d u ≤ slope B C d u
  · exact hn
  have := Rat.mul_pos (show 0 < r-l by grind) (show 0 < slope b c d u - slope B C d u by grind)
  grind

/-- The trapezoid rule is exact for the slope difference. -/
theorem orderedGain (a b c A B C d l r s t : Rat)
    (hl : slope b c d l ≤ slope B C d l)
    (hr : slope b c d r ≤ slope B C d r)
    (hs : l ≤ s) (hst : s ≤ t) (ht : t ≤ r) :
    power a b c d t - power a b c d s ≤ power A B C d t - power A B C d s := by
  have h := show 0 ≤ t-s by grind
  have p := Rat.mul_le_mul_of_nonneg_left
    (affineOrder b c B C d l r s hl hr (by grind)) h
  have q := Rat.mul_le_mul_of_nonneg_left
    (affineOrder b c B C d l r t hl hr (by grind)) h
  unfold power
  unfold slope at p q
  grind

/-- Endpoint slope tests reduce the whole family to two peak certificates. -/
theorem twoPeakCap (a b c A B C X Y Z d l r s t E : Rat)
    (hl : slope A B d l ≤ slope b c d l ∧ slope b c d l ≤ slope X Y d l)
    (hr : slope A B d r ≤ slope b c d r ∧ slope b c d r ≤ slope X Y d r)
    (hs : l ≤ s ∧ s ≤ r) (ht : l ≤ t ∧ t ≤ r)
    (left : power C A B d t - power C A B d s ≤ E)
    (right : power Z X Y d t - power Z X Y d s ≤ E) :
    power a b c d t - power a b c d s ≤ E := by
  by_cases h : s ≤ t
  · exact Rat.le_trans (orderedGain a b c Z X Y d l r s t hl.2 hr.2 hs.1 h ht.2) right
  · have := orderedGain C A B a b c d l r t s hl.1 hr.1 ht.1 (by grind) hs.2
    grind


/-- Transfer both directional caps to every objective in the slope interval. -/
theorem commonContactUpper (g a b c s t E : Rat)
    (hg : a ≤ g ∧ g ≤ b)
    (left : t ≤ s → (s-t)*(-a-c*(s-t)) ≤ E)
    (right : s ≤ t → (t-s)*(b-c*(t-s)) ≤ E) :
    g*(t-s)-c*(t-s)^2 ≤ E := by
  by_cases h : s ≤ t
  · have := Rat.mul_nonneg (show 0 ≤ b-g by grind) (show 0 ≤ t-s by grind)
    have := right h
    grind
  · have := Rat.mul_nonneg (show 0 ≤ g-a by grind) (show 0 ≤ s-t by grind)
    have := left (by grind)
    grind


/-- One slope sample orders gains even when the extremizing offsets
change inside the move. Reverse the slope comparison for negative moves. -/
theorem midpointGain (a b c d s t u g : Rat) (mid : 2*u = s+t)
    (ord : (t-s)*slope b c d u ≤ (t-s)*g) :
    4*(power a b c d t - power a b c d s) ≤
      (t-s)*(4*g+d*(t-s)^2) := by
  have eq : 4*(power a b c d t - power a b c d s) =
      (t-s)*(4*slope b c d u+d*(t-s)^2) := by
    have ht : t = 2*u-s := by grind
    rw [ht]
    unfold power slope
    grind
  rw [eq]
  grind

/-- Reconstruct the quadratic gain per unit displacement on a single
witness piece from its endpoint and midpoint samples. -/
theorem pieceGain (a b c l r x y z j : Rat)
    (hl : a+l*(b+l*c) = x) (hr : a+r*(b+r*c) = z)
    (hm : 4*a+2*(l+r)*b+(l+r)^2*c = 4*y) :
    let t := l+j*(r-l)
    t*(a+t*(b+t*c)) =
      t*(x+j*(z-x+2*(x+z-2*y)*(j-1))) := by
  intro t
  unfold t
  grind

/-- On a concave piece a derivative bracket bounds the unsampled peak.
The right derivative test is unnecessary at the domain endpoint. -/
theorem piecePeak (a b c d r u v t E : Rat)
    (ht : t ≤ r)
    (cu : c+d*(t+2*u) ≤ 0) (cv : c+d*(t+2*v) ≤ 0)
    (right : v = r ∨ slope b c d v ≤ 0)
    (pos : 0 ≤ slope b c d u)
    (endCap : power a b c d v ≤ E)
    (tanCap : power a b c d u+(v-u)*slope b c d u ≤ E) :
    power a b c d t ≤ E := by
  by_cases h : t ≤ v
  · have := Rat.mul_le_mul_of_nonneg_right cu (diffSq t u)
    have := Rat.mul_le_mul_of_nonneg_right h pos
    unfold power slope at *
    grind
  · have hv : 0 ≤ -slope b c d v := by grind
    have := Rat.mul_le_mul_of_nonneg_right cv (diffSq t v)
    have := Rat.mul_le_mul_of_nonneg_right (show v ≤ t by grind) hv
    unfold power slope at *
    grind

end BlochFresh

namespace BlochFresh

/-- A feasible move to u for one fixed offset pair supports regret at
every competing contact t, even when the maximizing offsets change. -/
theorem moveSupport (a b c d A B k s t u : Rat)
    (hk : 0 ≤ k) (ht : 0 ≤ t ∧ t ≤ 1) (hs : 0 ≤ s ∧ s ≤ 1)
    (hc : c ≤ -(9/10) ∧ c+3*d ≤ -(9/10)) :
    let F := fun x => A+(B-A)*x+k*power a b c d x
    F u - F s - (B-A+k*slope b c d s)*(t-s) + k*(9/10)*(t-s)^2 ≤
      F u - F t := by
  have h := pricedLine a b c d (power a b c d t) t s A B k
    Rat.le_refl hk ht hs hc
  dsimp at *
  grind

/-- Intersect an increasing and a decreasing support. The excess
over their common height controls displacement on either side. -/
theorem regretIntersection (f g p q s z t K E M : Rat)
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (left : f+p*(z-s) = E) (right : g-q*(z-s) = E)
    (hl : f+p*(t-s)+K*(t-s)^2 ≤ M)
    (hr : g-q*(t-s)+K*(t-s)^2 ≤ M) :
    E + K*(t-s)^2 ≤ M ∧
    E + p*(t-z) + K*(t-s)^2 ≤ M ∧
    E + q*(z-t) + K*(t-s)^2 ≤ M := by
  have h₁ : E + p*(t-z) + K*(t-s)^2 ≤ M := by grind
  have h₂ : E + q*(z-t) + K*(t-s)^2 ≤ M := by grind
  refine ⟨?_, h₁, h₂⟩
  by_cases h : z ≤ t
  · have := Rat.mul_nonneg hp (show 0 ≤ t-z by grind)
    grind
  · have := Rat.mul_nonneg hq (show 0 ≤ z-t by grind)
    grind

end BlochFresh

namespace BlochFresh

/-- A tilted combination of two active supports certifies both the
minimum of their quadratic model and a distance penalty. -/
theorem quadraticContact (f g p q K w x y H M : Rat)
    (hw : 0 ≤ w) (hw' : w ≤ 1)
    (balance : w*p - (1-w)*q + 2*K*x = 0)
    (active : w*(f+p*x) + (1-w)*(g-q*x) + K*x^2 = H)
    (hl : f+p*y+K*y^2 ≤ M) (hr : g-q*y+K*y^2 ≤ M) :
    H + K*(y-x)^2 ≤ M := by
  have h₁ := Rat.mul_nonneg hw (show 0 ≤ M-(f+p*y+K*y^2) by grind)
  have h₂ := Rat.mul_nonneg (show 0 ≤ 1-w by grind)
    (show 0 ≤ M-(g-q*y+K*y^2) by grind)
  have h₃ : (w*p - (1-w)*q + 2*K*x)*(y-x) = 0 := by rw [balance]; grind
  grind

/-- At an interior crossing the two one-sided derivatives also
give linear bounds on the contact error. -/
theorem crossingRadius (f p K x y H U : Rat)
    (active : f+p*x+K*x^2 = H) (cap : f+p*y+K*y^2 ≤ U) :
    (p+2*K*x)*(y-x) + K*(y-x)^2 ≤ U-H := by
  grind

end BlochFresh

namespace BlochFresh

/-- Newton applied to the derivative of a cubic has an exact quadratic residual. -/
theorem newtonResidual (b c d s n : Rat)
    (step : 2*(c+3*d*s)*(n-s) = -slope b c d s) :
    slope b c d n = 3*d*(n-s)^2 := by
  unfold slope at *
  grind

/-- A quartic error bound in the Newton displacement, with no division
by the derivative or assumption that the stationary point is rational. -/
theorem newtonPeakCap (a b c d s n t K : Rat)
    (step : 2*(c+3*d*s)*(n-s) = -slope b c d s)
    (hk : 0 < K) (curv : c+d*(t+2*n) ≤ -K) :
    4*K*(power a b c d t - power a b c d n) ≤ (3*d*(n-s)^2)^2 := by
  rw [← newtonResidual b c d s n step]
  exact residualCap a b c d n t K hk curv

/-- The endpoint curvatures keep Newton inside the bracket, even
when an endpoint is an inflection point. -/
theorem newtonInterior (c d u v s n A : Rat)
    (hu : u < s) (hv : s < v)
    (left : c+3*d*u ≤ 0) (right : c+3*d*v ≤ 0)
    (ha : A = -(c+3*d*s)) (pos : 0 < A)
    (step : 2*A*(n-s) = 3*d*(s-u)*(s-v)) :
    u < n ∧ n < v := by
  have h₁ := Rat.mul_pos (show 0 < s-u by grind)
    (show 0 < A-(c+3*d*v) by grind)
  have h₂ := Rat.mul_pos (show 0 < v-s by grind)
    (show 0 < A-(c+3*d*u) by grind)
  have e₁ := congrArg (fun x : Rat => x*(s-u)) ha
  have e₂ := congrArg (fun x : Rat => x*(v-s)) ha
  constructor
  · apply Classical.byContradiction
    intro h
    have := Rat.mul_nonneg (show 0 ≤ A by grind) (show 0 ≤ u-n by grind)
    grind
  · apply Classical.byContradiction
    intro h
    have := Rat.mul_nonneg (show 0 ≤ A by grind) (show 0 ≤ n-v by grind)
    grind

/-- A secant zero followed by Newton gives a fourth-order slope residual. -/
theorem secantNewton (b c d u v s n A : Rat)
    (sec : slope b c d s = 3*d*(s-u)*(s-v))
    (ha : A = -(c+3*d*s))
    (step : 2*(c+3*d*s)*(n-s) = -slope b c d s) :
    4*A^2*slope b c d n = 3*d*(3*d*(s-u)*(s-v))^2 := by
  rw [newtonResidual b c d s n step, ← sec]
  have h : 2*A*(n-s) = slope b c d s := by grind
  rw [← h]
  grind

/-- A Newton iterate with residual of the same sign as d can be
refined again without leaving the original descending bracket. -/
theorem repeatInterior (b c d u v n m B : Rat)
    (hu : u < n) (hv : n < v)
    (left : 0 < slope b c d u) (right : slope b c d v < 0)
    (hb : B = -(c+3*d*n)) (pos : 0 < B)
    (sign : 0 ≤ d*slope b c d n)
    (step : 2*B*(m-n) = slope b c d n) :
    u < m ∧ m < v := by
  have edge (t : Rat) :
      2*B*(m-t) = slope b c d t - 3*d*(t-n)^2 := by
    have := congrArg (fun x : Rat => x*(n-t)) hb
    unfold slope at *
    grind
  constructor
  · apply Classical.byContradiction
    intro h
    have := Rat.mul_pos pos (show 0 < n-m by grind)
    have hd : 0 ≤ -d := by
      apply Classical.byContradiction
      intro e
      have := Rat.mul_pos (show 0 < d by grind)
        (show 0 < -slope b c d n by grind)
      grind
    have := Rat.mul_nonneg hd (diffSq u n)
    have := Rat.mul_nonneg (show 0 ≤ B by grind) (show 0 ≤ u-m by grind)
    have := edge u
    grind
  · apply Classical.byContradiction
    intro h
    have := Rat.mul_pos pos (show 0 < m-n by grind)
    have hd : 0 ≤ d := by
      apply Classical.byContradiction
      intro e
      have := Rat.mul_pos (show 0 < -d by grind)
        (show 0 < slope b c d n by grind)
      grind
    have := Rat.mul_nonneg hd (diffSq v n)
    have := Rat.mul_nonneg (show 0 ≤ B by grind) (show 0 ≤ m-v by grind)
    have := edge v
    grind

/-- Exact residual transfer from the secant through two Newton steps. -/
theorem twiceResidual (b c d u v s n m A B : Rat)
    (sec : slope b c d s = 3*d*(s-u)*(s-v))
    (ha : A = -(c+3*d*s)) (hb : B = -(c+3*d*n))
    (first : 2*(c+3*d*s)*(n-s) = -slope b c d s)
    (second : 2*(c+3*d*n)*(m-n) = -slope b c d n) :
    4*B^2*(4*A^2)^2*slope b c d m =
      3*d*(3*d*(3*d*(s-u)*(s-v))^2)^2 := by
  rw [← secantNewton b c d u v s n A sec ha first,
      newtonResidual b c d n m second]
  have h : 2*B*(m-n) = slope b c d n := by grind
  rw [← h]
  grind


end BlochFresh

namespace BlochFresh

/-- A signed square test for the depressed cubic on its concave side. -/
theorem depressedCap (D z H : Rat) (hz : 0 ≤ z) (hh : 0 ≤ H)
    (test : 4*D^3 ≤ H^2) : 3*D*z-z^3 ≤ H := by
  by_cases h : 3*D-z^2 ≤ 0
  · have := Rat.mul_nonneg hz (show 0 ≤ -(3*D-z^2) by grind)
    grind
  have hd : 0 ≤ 4*D-z^2 := by
    have := diffSq z 0
    grind
  have gap := Rat.mul_nonneg (diffSq D (z^2)) hd
  have sq : (3*D*z-z^3)^2 ≤ H^2 := by grind
  apply Classical.byContradiction
  intro bad
  have pos := Rat.mul_pos (show 0 < (3*D*z-z^3)-H by grind)
    (show 0 < (3*D*z-z^3)+H by grind)
  grind

/-- Compare a rational ceiling with the descending stationary value
without constructing a square root. -/
theorem discriminantCap (a b c d t U D H : Rat) (hd : 0 < d^2)
    (concave : c+3*d*t ≤ 0) (disc : D = c^2-3*d*b)
    (height : H = 27*d^2*(U-a)-2*c^3+9*d*b*c)
    (hh : 0 ≤ H) (test : 4*D^3 ≤ H^2) :
    power a b c d t ≤ U := by
  have h := depressedCap D (-(c+3*d*t)) H (by grind) hh test
  rw [disc, height] at h
  apply Classical.byContradiction
  intro bad
  have := Rat.mul_pos hd (show 0 < power a b c d t - U by grind)
  unfold power at *
  grind

end BlochFresh

namespace BlochFresh

/-- Inward coordinate from the endpoint on the convex side. -/
theorem inwardFactor (a b c d e h x : Rat) :
    power a b c d (e+h*x) - power a b c d e =
      x*(h*slope b c d e + (c+3*d*e)*h^2*x + d*h^3*x^2) := by
  unfold power slope
  grind

/-- A projected vertex v of the quadratic quotient certifies the endpoint.
The derivative condition includes both boundary projections. -/
theorem quotientCap (A B C v x : Rat) (hc : 0 ≤ C) (hx : 0 ≤ x)
    (normal : (B-2*C*v)*(x-v) ≤ 0)
    (cap : A+B*v-C*v^2 ≤ 0) :
    x*(A+B*x-C*x^2) ≤ 0 := by
  have rem := Rat.mul_nonneg hc (diffSq x v)
  have h : 0 ≤ -(A+B*x-C*x^2) := by grind
  have := Rat.mul_nonneg hx h
  grind

/-- If the vertex projects to zero and A is positive, take a short
inward step satisfying (A-B+C)x=A. -/
theorem inwardWitness (A B C x : Rat) (hc : 0 ≤ C)
    (hx : 0 < x) (hu : x ≤ 1) (ha : 0 < A)
    (step : (A-B+C)*x = A) :
    0 < x*(A+B*x-C*x^2) := by
  have pos := Rat.mul_pos ha hx
  have rem := Rat.mul_nonneg hc (Rat.mul_nonneg (show 0 ≤ x by grind)
    (show 0 ≤ 1-x by grind))
  exact Rat.mul_pos hx (by grind)

/-- At an interior quotient vertex v, the inward gain at v+y is
v*E + E*y - C*v*y² - C*y³. Only y ≥ 0 can improve on v. -/
theorem vertexPeakCap (C v E x t : Rat) (hc : 0 < C) (hv : 0 < v)
    (he : 0 ≤ E) (hx : 0 ≤ x) (ht : 0 ≤ t)
    (gain : v*E ≤ (v+t)*(E-C*t^2)) :
    4*(C*v)*(x*(E-C*(x-v)^2) - (v+t)*(E-C*t^2)) ≤
      (E-2*C*v*t-3*C*t^2)^2 := by
  have hk := Rat.mul_pos hc hv
  by_cases h : v ≤ x
  · have curv : -C*v + (-C)*(x-v+2*t) ≤ -(C*v) := by
      have := Rat.mul_nonneg (show 0 ≤ C by grind) (show 0 ≤ x-v+2*t by grind)
      grind
    have cap := residualCap (v*E) E (-C*v) (-C) t (x-v) (C*v) hk curv
    unfold power slope at cap
    grind
  · have loss := Rat.mul_nonneg hx (Rat.mul_nonneg (show 0 ≤ C by grind) (diffSq x v))
    have := Rat.mul_le_mul_of_nonneg_right (show x ≤ v by grind) he
    have gap : 0 ≤ (v+t)*(E-C*t^2) - x*(E-C*(x-v)^2) := by grind
    have := Rat.mul_nonneg (show 0 ≤ C*v by grind) gap
    have := diffSq (E-2*C*v*t-3*C*t^2) 0
    grind

/-- Two substitutions into t = E/(2Cv+3Ct) give a cubic residual. -/
theorem vertexResidual (C v E u t : Rat)
    (first : 2*C*v*u = E) (second : (2*C*v+3*C*u)*t = E) :
    E-2*C*v*t-3*C*t^2 = 3*C*t*(u-t) ∧
    2*C*v*(u-t) = 3*C*u*t := by
  grind

/-- A positive inward slope at the far end certifies the whole interval.
The Taylor remainder has coefficient -C*(x+2*t), even left of v. -/
theorem vertexClip (C v E x t : Rat) (hc : 0 ≤ C) (hx : 0 ≤ x)
    (ht : 0 ≤ t) (bound : x ≤ v+t) (hs : 0 ≤ E-2*C*v*t-3*C*t^2) :
    x*(E-C*(x-v)^2) ≤ (v+t)*(E-C*t^2) := by
  have := Rat.mul_nonneg (show 0 ≤ v+t-x by grind) hs
  have := Rat.mul_nonneg (Rat.mul_nonneg hc (show 0 ≤ x+2*t by grind))
    (diffSq x (v+t))
  grind

/-- A Newton correction has an exactly quadratic slope defect. -/
theorem vertexNewtonSlope (C v E t p : Rat)
    (step : 2*C*(v+3*t)*(p-t) = E-2*C*v*t-3*C*t^2) :
    E-2*C*v*p-3*C*p^2 = -3*C*(p-t)^2 := by
  grind

/-- Clipping a Newton overshoot at a point past the peak can only
reduce its squared residual. -/
theorem vertexClipDefect (C v E t n p : Rat) (hc : 0 ≤ C) (hv : 0 ≤ v)
    (hp : 0 ≤ p) (hn : p ≤ n) (past : E-2*C*v*p-3*C*p^2 ≤ 0)
    (step : 2*C*(v+3*t)*(n-t) = E-2*C*v*t-3*C*t^2) :
    (E-2*C*v*p-3*C*p^2)^2 ≤ (3*C*(n-t)^2)^2 := by
  have hs := vertexNewtonSlope C v E t n step
  have h := Rat.mul_nonneg (Rat.mul_nonneg hc (show 0 ≤ n-p by grind))
    (show 0 ≤ 2*v+3*(n+p) by grind)
  have order : E-2*C*v*n-3*C*n^2 ≤ E-2*C*v*p-3*C*p^2 := by grind
  have sq := Rat.mul_nonneg
    (show 0 ≤ 3*C*(n-t)^2 + (E-2*C*v*p-3*C*p^2) by grind)
    (show 0 ≤ 3*C*(n-t)^2 - (E-2*C*v*p-3*C*p^2) by grind)
  grind

/-- The larger of the vertex and Newton heights covers both sides
of the vertex, including a clipped Newton trial. -/
theorem vertexNewtonCap (C v E x p H : Rat) (hc : 0 < C) (hv : 0 < v)
    (he : 0 ≤ E) (hx : 0 ≤ x) (hp : 0 ≤ p)
    (base : v*E ≤ H) (trial : (v+p)*(E-C*p^2) ≤ H) :
    4*(C*(v+2*p))*(x*(E-C*(x-v)^2)-H) ≤ (E-2*C*v*p-3*C*p^2)^2 := by
  have hk := Rat.mul_pos hc (show 0 < v+2*p by grind)
  have h0 := Rat.le_of_lt hk
  by_cases h : v ≤ x
  · have curv : -C*v + (-C)*(x-v+2*p) ≤ -(C*(v+2*p)) := by
      have := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt hc)
      grind
    have cap := residualCap (v*E) E (-C*v) (-C) p (x-v) _ hk curv
    unfold power slope at cap
    have := Rat.mul_le_mul_of_nonneg_left trial h0
    grind
  · have loss := Rat.mul_nonneg hx (Rat.mul_nonneg (Rat.le_of_lt hc) (diffSq x v))
    have := Rat.mul_le_mul_of_nonneg_right (show x ≤ v by grind) he
    have gap : 0 ≤ H-x*(E-C*(x-v)^2) := by grind
    have := Rat.mul_nonneg h0 gap
    have := diffSq (E-2*C*v*p-3*C*p^2) 0
    grind



/-- Recenter the cubic at any left witness with nonnegative derivative.
The translated coordinate is x+2*t, so the original half-line is covered. -/
theorem vertexBracketCap (v e x t p H : Rat)
    (hv : 0 < v) (hx : 0 ≤ x) (ht : 0 ≤ t) (hp : t ≤ p)
    (left : 0 ≤ e-2*v*t-3*t^2)
    (base : (v+t)*(e-t^2) ≤ H) (trial : (v+p)*(e-p^2) ≤ H) :
    4*(v+t+2*p)*(x*(e-(x-v)^2)-H) ≤ (e-2*v*p-3*p^2)^2 := by
  let r := e-2*v*t-3*t^2
  let B := H-(v+t)*(e-t^2)+(v+3*t)*r
  have cap := vertexNewtonCap 1 (v+3*t) r (x+2*t) (p-t) B
    (by decide) (by grind) left (by grind) (by grind)
    (by unfold B; grind) (by unfold B r; grind)
  unfold B r at cap
  grind


/-- Newton from the lower witness supplies an upper witness. Clipping
to the previous right endpoint preserves both the sign and defect bound. -/
theorem vertexPairedCap (v e y p d q x H : Rat)
    (hv : 0 < v) (hy : 0 ≤ y) (hp : y ≤ p) (hx : 0 ≤ x)
    (left : 0 ≤ e-2*v*y-3*y^2) (right : e ≤ 2*v*p+3*p^2)
    (step : 2*(v+3*y)*d = e-2*v*y-3*y^2)
    (clip : q = min p (y+d))
    (base : (v+y)*(e-y^2) ≤ H) (trial : (v+q)*(e-q^2) ≤ H) :
    y ≤ q ∧ q ≤ p ∧ e ≤ 2*v*q+3*q^2 ∧
      4*(v+y+2*q)*(x*(e-(x-v)^2)-H) ≤ 9*d^4 := by
  have hd : 0 ≤ d := by
    apply Classical.byContradiction
    intro bad
    have := Rat.mul_pos (show 0 < 2*(v+3*y) by grind) (show 0 < -d by grind)
    grind
  have bounds : y ≤ q ∧ q ≤ p ∧ q ≤ y+d ∧ (q = p ∨ q = y+d) := by
    rw [clip]
    cases (Rat.le_total : p ≤ y+d ∨ y+d ≤ p) with
    | inl h => simp [Min.min, h]; grind
    | inr h => simp [Min.min]; split <;> grind
  have upper : e ≤ 2*v*q+3*q^2 := by
    have := Rat.mul_nonneg hd hd
    rcases bounds.2.2.2 with h | h <;> rw [h] <;> grind
  have small : 2*v*q+3*q^2-e ≤ 3*d^2 := by
    have := Rat.mul_nonneg (show 0 ≤ y+d-q by grind)
      (show 0 ≤ 2*v+3*(y+d+q) by grind)
    grind
  refine ⟨bounds.1, bounds.2.1, upper, ?_⟩
  have cap := vertexBracketCap v e x y q H hv hx hy bounds.1 left base trial
  have := Rat.mul_nonneg (show 0 ≤ 3*d^2-(2*v*q+3*q^2-e) by grind)
    (show 0 ≤ 3*d^2+(2*v*q+3*q^2-e) by grind)
  grind

/-- Newton from the upper endpoint stays above the stationary point.
The new deficit is at most one quarter of the old one, even on wide brackets. -/
theorem vertexReturnCap (v e y q h r x H : Rat)
    (hv : 0 < v) (hy : 0 ≤ y) (hq : y ≤ q) (hx : 0 ≤ x)
    (left : 0 ≤ e-2*v*y-3*y^2) (right : e ≤ 2*v*q+3*q^2)
    (step : 2*(v+3*q)*h = 2*v*q+3*q^2-e) (move : r = q-h)
    (base : (v+y)*(e-y^2) ≤ H) (trial : (v+r)*(e-r^2) ≤ H) :
    y ≤ r ∧ r ≤ q ∧ 2*v*r+3*r^2-e = 3*h^2 ∧
    12*h^2 ≤ 2*v*q+3*q^2-e ∧ v+y+2*q ≤ 2*(v+y+2*r) ∧
    4*(v+y+2*r)*(x*(e-(x-v)^2)-H) ≤ 9*h^4 := by
  have pos : 0 < 2*(v+3*q) := by grind
  have hh : 0 ≤ h := by
    apply Classical.byContradiction
    intro bad
    have := Rat.mul_pos pos (show 0 < -h by grind)
    grind
  have lo : y ≤ r := by
    apply Classical.byContradiction
    intro bad
    have neg := Rat.mul_pos pos (show 0 < y-r by grind)
    have eq : 2*(v+3*q)*(y-r) = -(e-2*v*y-3*y^2)-3*((q-y)*(q-y)) := by
      rw [move]
      grind
    rw [eq] at neg
    have := Rat.mul_nonneg (show 0 ≤ q-y by grind) (show 0 ≤ q-y by grind)
    grind
  have small : 6*h ≤ v+3*q := by
    apply Classical.byContradiction
    intro bad
    have := Rat.mul_pos pos (show 0 < 6*h-(v+3*q) by grind)
    have := Rat.mul_nonneg hy hy
    have := Rat.mul_nonneg (show 0 ≤ v by grind) hy
    have := Rat.mul_pos hv hv
    grind
  have shrink := Rat.mul_nonneg hh (show 0 ≤ v+3*q-6*h by grind)
  have cap := vertexBracketCap v e x y r H hv hx hy lo left base trial
  have exactDefect : 2*v*r+3*r^2-e = 3*h^2 := by grind
  rw [show e-2*v*r-3*r^2 = -(3*h^2) by grind] at cap
  grind

/-- One rational refinement of the left witness from a right deficit.
The secant through t,p crosses zero on the left of the true root. -/
theorem vertexSecantLeft (v e t p u : Rat)
    (hv : 0 < v) (ht : 0 ≤ t) (hp : t ≤ p)
    (left : 0 ≤ e-2*v*t-3*t^2) (right : e ≤ 2*v*p+3*p^2)
    (step : (2*v+3*(p+t))*(p-u) = 2*v*p+3*p^2-e) :
    t ≤ u ∧ u ≤ p ∧ e-2*v*u-3*u^2 = 3*(p-u)*(u-t) ∧
    0 ≤ e-2*v*u-3*u^2 := by
  have pos : 0 < 2*v+3*(p+t) := by grind
  have lo : t ≤ u := by
    apply Classical.byContradiction
    intro bad
    have := Rat.mul_pos pos (show 0 < t-u by grind)
    grind
  have hi : u ≤ p := by
    apply Classical.byContradiction
    intro bad
    have := Rat.mul_pos pos (show 0 < u-p by grind)
    grind
  have := Rat.mul_nonneg (show 0 ≤ p-u by grind) (show 0 ≤ u-t by grind)
  grind

/-- A second secant with the same right endpoint. The exact residual
ratio gives a scaled global cap without dividing by either residual. -/
theorem vertexDoubleSecant (v e t p u w x H : Rat)
    (hv : 0 < v) (ht : 0 ≤ t) (hp : t ≤ p) (hx : 0 ≤ x)
    (left : 0 ≤ e-2*v*t-3*t^2) (right : e ≤ 2*v*p+3*p^2)
    (first : (2*v+3*(p+t))*(p-u) = 2*v*p+3*p^2-e)
    (second : (2*v+3*(p+u))*(p-w) = 2*v*p+3*p^2-e)
    (base : (v+w)*(e-w^2) ≤ H) :
    t ≤ u ∧ u ≤ w ∧ w ≤ p ∧ 0 ≤ e-2*v*w-3*w^2 ∧
    (2*v+3*(p+u))*(e-2*v*w-3*w^2) = 3*(p-w)*(e-2*v*u-3*u^2) ∧
    (2*v+3*(p+u))^2 * (4*(v+3*w)*(x*(e-(x-v)^2)-H)) ≤
      (3*(p-w)*(e-2*v*u-3*u^2))^2 := by
  obtain ⟨tu, up, _, ru⟩ := vertexSecantLeft v e t p u hv ht hp left right first
  have hu : 0 ≤ u := by grind
  obtain ⟨uw, wp, eq, rw'⟩ := vertexSecantLeft v e u p w hv hu up ru right second
  have travel : (2*v+3*(p+u))*(w-u) = e-2*v*u-3*u^2 := by grind
  have ratio : (2*v+3*(p+u))*(e-2*v*w-3*w^2) =
      3*(p-w)*(e-2*v*u-3*u^2) := by
    rw [eq, ← travel]
    grind
  refine ⟨tu, uw, wp, rw', ratio, ?_⟩
  have cap := vertexBracketCap v e x w w H hv hx (by grind) (by grind) rw' base base
  rw [← ratio, show v+3*w = v+w+2*w by grind,
      show ((2*v+3*(p+u))*(e-2*v*w-3*w^2))^2 =
        (2*v+3*(p+u))^2*(e-2*v*w-3*w^2)^2 by grind]
  have pos : 0 ≤ 2*v+3*(p+u) := by grind
  apply Rat.mul_le_mul_of_nonneg_left cap
  rw [show (2*v+3*(p+u))^2 = (2*v+3*(p+u))*(2*v+3*(p+u)) by grind]
  exact Rat.mul_nonneg pos pos


/-- In units of C, z is the slope deficit at p. Halley's denominator
is positive and the backward step stays strictly inside (0,p). -/
theorem vertexHalleyInside (v p e z k K s : Rat)
    (hv : 0 < v) (hp : 0 < p) (he : 0 < e) (hz : 0 < z)
    (deficit : z = 2*v*p+3*p^2-e) (curv : k = v+3*p)
    (den : K = 4*k^2-3*z) (step : K*s = 2*k*z) :
    3*k^2 < K ∧ 0 < s ∧ s < p := by
  have hk : 0 < k := by grind
  have vv := Rat.mul_pos hv hv
  have kk := Rat.mul_pos hk hk
  have ke : k^2 = 3*z+v^2+3*e := by grind
  have bound : 3*k^2 < K := by grind
  have pos : 0 < K := by grind
  have prod := Rat.mul_pos hk hz
  have hs : 0 < s := by
    apply Classical.byContradiction; intro h
    have := Rat.mul_nonneg (Rat.le_of_lt pos) (show 0 ≤ -s by grind)
    grind
  have pp := Rat.mul_pos hp hp
  have gap := Rat.mul_pos hp (show 0 < 9*p^2 by
    grind)
  have extra := Rat.mul_pos he (show 0 < 2*v+9*p by grind)
  have id : K*p-2*k*z = p*(9*p^2)+e*(2*v+9*p) := by grind
  refine ⟨bound, hs, ?_⟩
  apply Classical.byContradiction; intro h
  have := Rat.mul_nonneg (Rat.le_of_lt pos) (show 0 ≤ s-p by grind)
  grind

/-- Exact cubic transfer of the normalized slope deficit. -/
theorem vertexHalleyResidual (k z K s : Rat)
    (den : K = 4*k^2-3*z) (step : K*s = 2*k*z) :
    K^2*(z-2*k*s+3*s^2) = 9*z^3 := by
  have sq := congrArg (fun a : Rat => a^2) step
  have lin := congrArg (fun a : Rat => 2*k*K*a) step
  grind

/-- A lower Halley step stays feasible even on wide brackets. -/
theorem vertexLeftHalley (v e w p k r K s : Rat)
    (hv : 0 < v) (hw : 0 ≤ w) (hp : w ≤ p)
    (right : e ≤ 2*v*p+3*p^2)
    (curv : k = v+3*w) (res : r = e-2*v*w-3*w^2) (hr : 0 ≤ r)
    (den : K = 4*k^2+3*r) (step : K*s = 2*k*r) :
    0 < K ∧ 0 ≤ s ∧ w+s ≤ p ∧ 0 ≤ e-2*v*(w+s)-3*(w+s)^2 ∧
    K^2*(e-2*v*(w+s)-3*(w+s)^2) = 9*r^3 := by
  have hk : 0 < k := by grind
  have kk := Rat.mul_pos hk hk
  have pos : 0 < K := by grind
  have hs : 0 ≤ s := by
    have := Rat.mul_nonneg (show 0 ≤ k by grind) hr
    apply Classical.byContradiction
    intro bad
    have := Rat.mul_pos pos (show 0 < -s by grind)
    grind
  have idn := vertexHalleyResidual k (-r) K (-s) (by grind) (by grind)
  have eq : K^2*(e-2*v*(w+s)-3*(w+s)^2) = 9*r^3 := by grind
  have left : 0 ≤ e-2*v*(w+s)-3*(w+s)^2 := by
    have := Rat.mul_nonneg (Rat.mul_nonneg hr hr) hr
    apply Classical.byContradiction
    intro bad
    have := Rat.mul_pos (Rat.mul_pos pos pos)
      (show 0 < -(e-2*v*(w+s)-3*(w+s)^2) by grind)
    grind
  refine ⟨pos, hs, ?_, left, eq⟩
  apply Classical.byContradiction
  intro bad
  have := Rat.mul_pos (show 0 < w+s-p by grind)
    (show 0 < 2*v+3*(w+s+p) by grind)
  grind

/-- Clear the Halley denominator to certify the height directly
from the old slope deficit, even after clipping the Newton step. -/
theorem vertexHalleyCap (C v E x p H k z K s : Rat)
    (hc : 0 < C) (hv : 0 < v) (he : 0 ≤ E) (hx : 0 ≤ x)
    (hp : s ≤ p) (base : v*E ≤ H)
    (trial : (v+(p-s))*(E-C*(p-s)^2) ≤ H)
    (deficit : C*z = 2*C*v*p+3*C*p^2-E) (curv : k = v+3*p)
    (den : K = 4*k^2-3*z) (step : K*s = 2*k*z) :
    (K^2)^2*(4*(C*(v+2*(p-s)))*(x*(E-C*(x-v)^2)-H)) ≤ (9*C*z^3)^2 := by
  have cap := vertexNewtonCap C v E x (p-s) H hc hv he hx (by grind) base trial
  have transfer := vertexHalleyResidual k z K s den step
  have slopeEq : E-2*C*v*(p-s)-3*C*(p-s)^2 = -C*(z-2*k*s+3*s^2) := by grind
  rw [slopeEq] at cap
  have pos : 0 ≤ (K^2)^2 := by have := diffSq (K^2) 0; grind
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left cap pos)
  rw [show 9*C*z^3 = C*(K^2*(z-2*k*s+3*s^2)) by rw [transfer]; grind]
  grind

/-- An upper radical gives a relative bound on the slope. -/
theorem vertexRadicalSlope (v e U t r a : Rat)
    (hv : 0 ≤ v) (hu : 0 < U) (ht : 0 < t) (ha : 0 ≤ a)
    (upper : v^2+3*e ≤ U^2) (tight : U^2-(v^2+3*e) ≤ a*U^2)
    (trial : e = (v+U)*t) (res : r = e-2*v*t-3*t^2) :
    0 ≤ r ∧ r ≤ a*e := by
  have id : (v+U)*r = (U^2-(v^2+3*e))*t := by grind
  have pos : 0 < v+U := by grind
  have vv := Rat.mul_nonneg hv hv
  have vu := Rat.mul_nonneg hv (Rat.le_of_lt hu)
  have bound := Rat.mul_le_mul_of_nonneg_left
    (show U^2 ≤ (v+U)^2 by grind) ha
  have lo := Rat.mul_nonneg (show 0 ≤ U^2-(v^2+3*e) by grind) (Rat.le_of_lt ht)
  have hi := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans tight bound) (Rat.le_of_lt ht)
  constructor
  · apply Classical.byContradiction; intro h
    have := Rat.mul_pos pos (show 0 < -r by grind)
    grind
  · apply Classical.byContradiction; intro h
    have := Rat.mul_pos pos (show 0 < r-a*e by grind)
    rw [trial] at this
    grind

/-- Gain above the vertex absorbs the curvature denominator. -/
theorem vertexGainScale (v e t r G : Rat)
    (hv : 0 ≤ v) (he : 0 ≤ e) (ht : 0 ≤ t) (hr : 0 ≤ r)
    (res : r = e-2*v*t-3*t^2) (gain : G = (v+t)*(e-t^2)-v*e) :
    (e-r)*e ≤ 4*(v+2*t)*G := by
  have tt := Rat.mul_nonneg ht ht
  have slack := Rat.mul_nonneg ht (show 0 ≤ r+t^2 by grind)
  have h := Rat.mul_nonneg (show 0 ≤ v+2*t by grind)
    (show 0 ≤ 2*G-t*e by grind)
  have := Rat.mul_nonneg tt he
  rw [res]
  grind

/-- Uniform relative error for the improvement over the vertex. -/
theorem vertexRelativeCap (v e t r G x a : Rat)
    (hv : 0 < v) (he : 0 < e) (ht : 0 < t) (hx : 0 ≤ x)
    (hr : 0 ≤ r) (small : r ≤ a*e) (ha : a < 1)
    (res : r = e-2*v*t-3*t^2) (gain : G = (v+t)*(e-t^2)-v*e) :
    (1-a)*(x*(e-(x-v)^2)-(v*e+G)) ≤ a^2*G := by
  have scale := vertexGainScale v e t r G (Rat.le_of_lt hv)
    (Rat.le_of_lt he) (Rat.le_of_lt ht) hr res gain
  have pos := Rat.mul_pos (show 0 < 1-a by grind) he
  have lower := Rat.mul_le_mul_of_nonneg_right small (Rat.le_of_lt he)
  have gg := Rat.mul_pos pos he
  have k : 0 < 4*(v+2*t) := by grind
  have g : 0 ≤ G := by
    apply Classical.byContradiction; intro h
    have := Rat.mul_pos k (show 0 < -G by grind)
    grind
  have cap := vertexNewtonCap 1 v e x t (v*e+G) (by decide) hv
    (Rat.le_of_lt he) hx (Rat.le_of_lt ht) (by grind) (by grind)
  have sq := Rat.mul_nonneg (show 0 ≤ a*e-r by grind) (show 0 ≤ a*e+r by grind)
  have h1 := Rat.mul_le_mul_of_nonneg_left cap (show 0 ≤ 1-a by grind)
  have eq : e-2*1*v*t-3*1*t^2 = r := by grind
  rw [eq] at h1
  have h2 := Rat.mul_nonneg (show 0 ≤ 1-a by grind) sq
  have h3 := Rat.mul_nonneg (show 0 ≤ a^2 by have := diffSq a 0; grind)
    (show 0 ≤ 4*(v+2*t)*G-(1-a)*e^2 by grind)
  apply Classical.byContradiction; intro h
  have := Rat.mul_pos k (show 0 < (1-a)*(x*(e-(x-v)^2)-(v*e+G))-a^2*G by grind)
  grind

private theorem cubeOrder (x y : Rat) (hx : 0 ≤ x) (h : x ≤ y) :
    0 ≤ x^3 ∧ x^3 ≤ y^3 := by
  have hy := Rat.le_trans hx h
  have xx := Rat.mul_nonneg hx hx
  have yy := Rat.mul_nonneg hy hy
  have xy := Rat.mul_nonneg hx hy
  have := Rat.mul_nonneg (show 0 ≤ y-x by grind)
    (show 0 ≤ x*x+x*y+y*y by grind)
  have := Rat.mul_nonneg xx hx
  grind

/-- One Halley step on the radical cubes the relative squared defect. -/
theorem radicalHalley (D U W a : Rat) (hd : 0 ≤ D) (hu : 0 < U)
    (ha : 0 ≤ a) (upper : D ≤ U^2) (tight : U^2-D ≤ a*U^2)
    (step : W*(3*U^2+D) = U*(U^2+3*D)) :
    0 < W ∧ D ≤ W^2 ∧ W^2-D ≤ a^3*W^2 := by
  have uu := Rat.mul_pos hu hu
  have den : 0 < 3*U^2+D := by grind
  have num := Rat.mul_pos hu (show 0 < U^2+3*D by grind)
  have hw : 0 < W := by
    apply Classical.byContradiction; intro h
    have := Rat.mul_nonneg (show 0 ≤ -W by grind) (Rat.le_of_lt den)
    grind
  have eq := congrArg (fun z : Rat => z*z) step
  have id : (W^2-D)*(3*U^2+D)^2 = (U^2-D)^3 := by grind
  have cub := cubeOrder (U^2-D) (a*U^2) (by grind) tight
  have aa := (cubeOrder a a ha Rat.le_refl).1
  have extra := Rat.mul_nonneg (Rat.le_of_lt uu)
    (Rat.mul_nonneg hd (show 0 ≤ 6*U^2+9*D by grind))
  have bound := Rat.mul_nonneg aa extra
  have pos : 0 < (3*U^2+D)^2 := by have := Rat.mul_pos den den; grind
  refine ⟨hw, ?_, ?_⟩
  · apply Classical.byContradiction; intro h
    have := Rat.mul_pos (show 0 < D-W^2 by grind) pos
    grind
  · have scaled := congrArg (fun z : Rat => a^3*z) eq
    apply Classical.byContradiction; intro h
    have := Rat.mul_pos (show 0 < W^2-D-a^3*W^2 by grind) pos
    grind

/-- The refined trial is interior and has sixth-order relative height error. -/
theorem vertexHalleyRelative (v e U W t r G x a : Rat)
    (hv : 0 < v) (he : 0 < e) (hx : 0 ≤ x)
    (inside : e < (1-v)*(3-v)) (unit : v < 1)
    (hu : 0 < U) (ha : 0 ≤ a) (small : a < 1)
    (upper : v^2+3*e ≤ U^2) (tight : U^2-(v^2+3*e) ≤ a*U^2)
    (step : W*(3*U^2+(v^2+3*e)) = U*(U^2+3*(v^2+3*e)))
    (trial : e = (v+W)*t) (res : r = e-2*v*t-3*t^2)
    (gain : G = (v+t)*(e-t^2)-v*e) :
    0 < t ∧ t < 1-v ∧
    (1-a^3)*(x*(e-(x-v)^2)-(v*e+G)) ≤ a^6*G := by
  have vv := Rat.mul_pos hv hv
  obtain ⟨hw, lo, hi⟩ := radicalHalley (v^2+3*e) U W a
    (by grind) hu ha upper tight step
  have ht : 0 < t := by
    apply Classical.byContradiction; intro h
    have := Rat.mul_nonneg (show 0 ≤ v+W by grind) (show 0 ≤ -t by grind)
    grind
  have aa := Rat.mul_nonneg ha ha
  have ac := (cubeOrder a a ha Rat.le_refl).1
  have lt : a^3 < 1 := by
    have := Rat.mul_pos (show 0 < 1-a by grind) (show 0 < 1+a+a*a by grind)
    grind
  obtain ⟨hr, bound⟩ := vertexRadicalSlope v e W t r (a^3)
    (Rat.le_of_lt hv) hw ht ac lo hi trial res
  refine ⟨ht, ?_, ?_⟩
  · apply Classical.byContradiction; intro h
    have := Rat.mul_nonneg (show 0 ≤ t-(1-v) by grind)
      (show 0 ≤ 2*v+3*(t+(1-v)) by grind)
    grind
  · have cap := vertexRelativeCap v e t r G x (a^3) hv he ht hx hr bound lt res gain
    rw [show a^6 = (a^3)^2 by grind]
    exact cap

/-- A nonnegative relative slope defect controls the Newton displacement
even when the curvature tends to zero. -/
theorem vertexStepScale (v e t r k h a : Rat)
    (hk : 0 < k) (curv : k = v+3*t) (res : r = e-2*v*t-3*t^2)
    (step : 2*k*h = r) (ha : 0 ≤ a) (small : r ≤ a*e) :
    6*(1-a)*h ≤ a*k := by
  have := Rat.mul_nonneg ha (diffSq v 0)
  apply Classical.byContradiction
  intro bad
  have := Rat.mul_pos hk (show 0 < 6*(1-a)*h-a*k by grind)
  have scaled := congrArg (fun z : Rat => a*z) (step.trans res)
  subst k
  grind

/-- Clipping preserves the fourth-order residual bound. H includes
the feasible Newton sample and the vertex. -/
theorem vertexRefinedCap (v e t r k h p H x a : Rat)
    (hv : 0 < v) (he : 0 ≤ e) (hx : 0 ≤ x) (ht : 0 ≤ t)
    (curv : k = v+3*t) (res : r = e-2*v*t-3*t^2)
    (step : 2*k*h = r) (ha : 0 ≤ a) (lt : a < 1) (small : r ≤ a*e)
    (hp : t ≤ p) (hn : p ≤ t+h) (past : e-2*v*p-3*p^2 ≤ 0)
    (base : v*e ≤ H) (trial : (v+p)*(e-p^2) ≤ H) :
    16*(1-a)^2*(4*(v+2*p)*(x*(e-(x-v)^2)-H)) ≤ a^2*r^2 := by
  have hk : 0 < k := by grind
  have scale := vertexStepScale v e t r k h a hk curv res step ha small
  have hh : 0 ≤ h := by grind
  have cmp := Rat.mul_le_mul_of_nonneg_right scale hh
  have pos := Rat.mul_nonneg (show 0 ≤ 1-a by grind) (Rat.mul_nonneg hh hh)
  have sq := Rat.mul_nonneg (show 0 ≤ a*k*h-6*(1-a)*h*h by grind)
    (show 0 ≤ a*k*h+6*(1-a)*h*h by grind)
  have bound : 16*(1-a)^2*(3*h^2)^2 ≤ a^2*r^2 := by
    rw [← step]
    grind
  have clip := vertexClipDefect 1 v e t (t+h) p (by decide) (Rat.le_of_lt hv)
    (by grind) hn (by grind) (by rw [curv] at step; grind)
  have cap := vertexNewtonCap 1 v e x p H (by decide) hv he hx (by grind)
    base (by grind)
  have raw : 4*(v+2*p)*(x*(e-(x-v)^2)-H) ≤ (3*h^2)^2 := by grind
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left raw
    (show 0 ≤ 16*(1-a)^2 by have := diffSq 1 a; grind)) bound


/-- A curvature budget at the Newton step survives endpoint clipping. -/
theorem vertexBudget (D h k z K : Rat)
    (hd : 0 ≤ D) (hh : 0 ≤ h) (scale : 6*D*h ≤ k)
    (clip : z ≤ 3*h^2) (den : 3*k^2 ≤ K) :
    3*(12*D^2)*z ≤ K := by
  have pos := Rat.mul_nonneg hd hh
  have sq := Rat.mul_nonneg (show 0 ≤ k-6*D*h by grind)
    (show 0 ≤ k+6*D*h by grind)
  have := Rat.mul_le_mul_of_nonneg_left clip (Rat.pow_nonneg (n := 2) hd)
  grind

/-- The correction cannot cross the original lower sample, even
when clipping leaves only a displacement d of the Newton step. -/
theorem vertexCorrectionInside (k z K s d : Rat)
    (hk : 0 < k) (hd : 0 ≤ d) (width : 3*d ≤ k)
    (hz : 0 ≤ z) (clip : z ≤ 3*d^2)
    (den : 3*k^2 ≤ K) (step : K*s = 2*k*z) :
    0 ≤ s ∧ s ≤ d := by
  have kk := Rat.mul_pos hk hk
  have pos : 0 < K := by grind
  have kz := Rat.mul_nonneg (Rat.le_of_lt hk) hz
  have dz := Rat.mul_le_mul_of_nonneg_right width hd
  have cmp := Rat.mul_le_mul_of_nonneg_left
    (show z ≤ k*d by grind) (Rat.le_of_lt hk)
  have lim := Rat.mul_le_mul_of_nonneg_right den hd
  have extra := Rat.mul_nonneg (Rat.le_of_lt kk) hd
  constructor
  · apply Classical.byContradiction
    intro bad
    have := Rat.mul_pos pos (show 0 < -s by grind)
    grind
  · apply Classical.byContradiction
    intro bad
    have := Rat.mul_pos pos (show 0 < s-d by grind)
    grind

/-- A budget M on the normalized deficit contracts the slope by M². -/
theorem vertexContraction (M k z K s : Rat)
    (hm : 0 ≤ M) (hz : 0 ≤ z) (hk : 0 < K) (budget : 3*M*z ≤ K)
    (den : K = 4*k^2-3*z) (step : K*s = 2*k*z) :
    M^2*(z-2*k*s+3*s^2) ≤ z := by
  have pos := Rat.mul_nonneg hm hz
  have sq := Rat.mul_nonneg (show 0 ≤ K-3*M*z by grind)
    (show 0 ≤ K+3*M*z by grind)
  have bound := Rat.mul_nonneg sq hz
  have eq := congrArg (fun a : Rat => M^2*a) (vertexHalleyResidual k z K s den step)
  apply Classical.byContradiction
  intro bad
  have := Rat.mul_pos (Rat.mul_pos hk hk)
    (show 0 < M^2*(z-2*k*s+3*s^2)-z by grind)
  grind


/-- Keep the curvature gained over the actual clipped displacement d. -/
theorem vertexSharpBudget (D d k z K : Rat)
    (hd : 0 ≤ d) (hD : 0 ≤ D) (width : (6*D+3)*d ≤ k)
    (clip : z ≤ 3*d^2) (den : K = 4*k^2-3*z) :
    3*((4*D+2)^2-1)*z ≤ K := by
  have pos := Rat.mul_nonneg hD hd
  have sq := Rat.mul_nonneg (show 0 ≤ k-(6*D+3)*d by grind)
    (show 0 ≤ k+(6*D+3)*d by grind)
  have := Rat.mul_le_mul_of_nonneg_left clip (diffSq (4*D+2) 0)
  grind

/-- Transfer a certified slope contraction to a relative height bound.
A can bundle any number of successive slope improvement factors. -/
theorem vertexTransfer (L A r w B C G gap : Rat)
    (hl : 0 ≤ L) (ha : 0 ≤ A) (hw : 0 ≤ w) (hb : 0 < B)
    (order : B ≤ C) (scale : L*r^2 ≤ B*G)
    (contract : A*w ≤ r) (cap : C*gap ≤ w^2) :
    L*A^2*gap ≤ G := by
  have aw := Rat.mul_nonneg ha hw
  have sq := Rat.mul_nonneg (show 0 ≤ r-A*w by grind) (show 0 ≤ r+A*w by grind)
  have h := Rat.mul_le_mul_of_nonneg_left cap (Rat.pow_nonneg (n := 2) ha)
  have bound := Rat.mul_le_mul_of_nonneg_left
    (show A^2*C*gap ≤ r^2 by grind) hl
  have g : 0 ≤ G := by
    have := Rat.mul_nonneg hl (diffSq r 0)
    apply Classical.byContradiction
    intro bad
    have := Rat.mul_pos hb (show 0 < -G by grind)
    grind
  have := Rat.mul_le_mul_of_nonneg_right order g
  apply Classical.byContradiction
  intro bad
  have := Rat.mul_pos (show 0 < C by grind) (show 0 < L*A^2*gap-G by grind)
  grind

/-- Combined relative cap at a corrected point q, with P*r ≤ e. -/
theorem vertexCorrectedRelative (v e t r G P A q w x H : Rat)
    (hv : 0 < v) (he : 0 ≤ e) (ht : 0 ≤ t) (hr : 0 ≤ r)
    (res : r = e-2*v*t-3*t^2) (gain : G = (v+t)*(e-t^2)-v*e)
    (hp : 1 ≤ P) (small : P*r ≤ e) (ha : 0 ≤ A) (hq : t ≤ q)
    (deficit : w = 2*v*q+3*q^2-e) (hw : 0 ≤ w) (contract : A*w ≤ r)
    (hx : 0 ≤ x) (base : v*e ≤ H) (trial : (v+q)*(e-q^2) ≤ H) :
    P*(P-1)*A^2*(x*(e-(x-v)^2)-H) ≤ G := by
  have scale := vertexGainScale v e t r G (Rat.le_of_lt hv) he ht hr res gain
  have pr := Rat.mul_nonneg (show 0 ≤ P-1 by grind) hr
  have left := Rat.mul_le_mul_of_nonneg_right small pr
  have right := Rat.mul_le_mul_of_nonneg_left small he
  have cap := vertexNewtonCap 1 v e x q H (by decide) hv he hx (by grind)
    base (by grind)
  refine vertexTransfer _ A r w (4*(v+2*t)) (4*(v+2*q)) G _
    (Rat.mul_nonneg (by grind) (by grind)) ha hw (by grind) (by grind)
    (by grind) contract ?_
  rw [deficit]
  grind

/-- Combine the Newton slope estimate with the sharp clipped Halley budget. -/
theorem vertexCombinedSlope (D d k z K s r : Rat)
    (hd : 0 ≤ d) (hD : 0 ≤ D) (width : (6*D+3)*d ≤ k)
    (hz : 0 ≤ z) (clip : z ≤ 3*d^2) (newton : 4*D*z ≤ r)
    (hk : 0 < K) (den : K = 4*k^2-3*z) (step : K*s = 2*k*z) :
    0 ≤ z-2*k*s+3*s^2 ∧
    4*D*((4*D+2)^2-1)^2*(z-2*k*s+3*s^2) ≤ r := by
  have budget := vertexSharpBudget D d k z K hd hD width clip den
  have dd := Rat.mul_nonneg hD hD
  have bound := vertexContraction _ k z K s (by grind) hz hk budget den step
  constructor
  · have eq := vertexHalleyResidual k z K s den step
    have := Rat.pow_nonneg (n := 3) hz
    apply Classical.byContradiction
    intro bad
    have := Rat.mul_pos (Rat.mul_pos hk hk)
      (show 0 < -(z-2*k*s+3*s^2) by grind)
    grind
  · have := Rat.mul_le_mul_of_nonneg_left bound hD
    grind

/-- The curvature discriminant is unchanged under translation. This
propagates both the budget and the accumulated slope factor. -/
theorem vertexRenew (M A k z K s r w : Rat)
    (hm : 3 ≤ M) (ha : 0 ≤ A) (hz : 0 ≤ z) (hk : 0 < K)
    (budget : 3*M*z ≤ K) (bound : A*z ≤ r)
    (den : K = 4*k^2-3*z) (step : K*s = 2*k*z)
    (tail : w = z-2*k*s+3*s^2) :
    0 ≤ w ∧ A*M^2*w ≤ r ∧
    3*(3+(M-3)*M^2)*w ≤ 4*(k-3*s)^2-3*w := by
  have shrink : M^2*w ≤ z := by
    rw [tail]
    exact vertexContraction M k z K s (by grind) hz hk budget den step
  have disc : (k-3*s)^2-3*w = k^2-3*z := by grind
  have acc := Rat.mul_le_mul_of_nonneg_left shrink ha
  have nextBudget := Rat.mul_le_mul_of_nonneg_left shrink
    (show 0 ≤ M-3 by grind)
  refine ⟨?_, by grind, by grind⟩
  have eq := vertexHalleyResidual k z K s den step
  have := Rat.pow_nonneg (n := 3) hz
  apply Classical.byContradiction
  intro bad
  have := Rat.mul_pos (Rat.mul_pos hk hk) (show 0 < -w by grind)
  grind

/-- A nonnegative slope at the left sample suffices for every
subsequent right correction, even after the first step. -/
theorem vertexRenewInside (k z K s d r : Rat)
    (hk : 0 < k) (hd : 0 ≤ d) (hz : 0 ≤ z) (hr : 0 ≤ r)
    (left : z+r = 2*k*d-3*d^2)
    (den : K = 4*k^2-3*z) (step : K*s = 2*k*z) :
    0 < K ∧ 0 ≤ s ∧ s ≤ d := by
  have sq := diffSq k (3*d)
  have kk := Rat.mul_pos hk hk
  have pos : 0 < K := by grind
  have kz := Rat.mul_nonneg (Rat.le_of_lt hk) hz
  have kr := Rat.mul_nonneg (Rat.le_of_lt hk) hr
  have rem := Rat.mul_nonneg hd (show 0 ≤ 2*k*d-z by
    have := diffSq d 0
    grind)
  have scaled := congrArg (fun a : Rat => a*d) den
  have id := congrArg (fun a : Rat => 2*k*a) left
  refine ⟨pos, ?_, ?_⟩
  · apply Classical.byContradiction
    intro bad
    have := Rat.mul_pos pos (show 0 < -s by grind)
    grind
  · apply Classical.byContradiction
    intro bad
    have := Rat.mul_pos pos (show 0 < s-d by grind)
    grind

/-- A right sample with certified slope and curvature budgets. -/
def vertexReady (v e t r p M A : Rat) : Prop :=
  t ≤ p ∧ 3 ≤ M ∧ 0 ≤ A ∧
  let z := 2*v*p+3*p^2-e
  0 ≤ z ∧ A*z ≤ r ∧ 3*M*z ≤ 4*(v+3*p)^2-3*z

/-- Only the step equation is needed from the implementation.
The initial left witness works for the whole trajectory. -/
theorem vertexTrajectory (v e t r : Rat) (p M A : Nat → Rat)
    (hv : 0 < v) (ht : 0 ≤ t) (hr : 0 ≤ r)
    (res : r = e-2*v*t-3*t^2)
    (init : vertexReady v e t r (p 0) (M 0) (A 0))
    (n : Nat)
    (steps : ∀ i < n,
      let z := 2*v*p i+3*(p i)^2-e
      let k := v+3*p i
      (4*k^2-3*z)*(p i-p (i+1)) = 2*k*z ∧
      M (i+1) = 3+(M i-3)*(M i)^2 ∧ A (i+1) = A i*(M i)^2) :
    p n ≤ p 0 ∧ vertexReady v e t r (p n) (M n) (A n) := by
  induction n with
  | zero => exact ⟨Rat.le_refl, init⟩
  | succ i ih =>
    obtain ⟨upper, lower, hm, ha, hz, bound, budget⟩ :=
      ih (fun j hj => steps j (Nat.lt_succ_of_lt hj))
    obtain ⟨step, nextM, nextA⟩ := steps i (Nat.lt_succ_self i)
    let z := 2*v*p i+3*(p i)^2-e
    let k := v+3*p i
    let s := p i-p (i+1)
    let w := 2*v*p (i+1)+3*(p (i+1))^2-e
    have left : z+r = 2*k*(p i-t)-3*(p i-t)^2 := by unfold z k; grind
    obtain ⟨pos, hs, hd⟩ := vertexRenewInside k z _ s (p i-t) r
      (by unfold k; grind) (by grind) hz hr left rfl step
    have tail : w = z-2*k*s+3*s^2 := by unfold w z k s; grind
    obtain ⟨hw, acc, renew⟩ := vertexRenew (M i) (A i) k z _ s r w
      hm ha hz pos budget bound rfl step tail
    have sq := Rat.pow_nonneg (n := 2) (show 0 ≤ M i by grind)
    have inc := Rat.mul_nonneg (show 0 ≤ M i-3 by grind) sq
    have shift : k-3*s = v+3*p (i+1) := by unfold k s; grind
    rw [shift] at renew
    rw [nextM, nextA]
    unfold s at hs hd
    exact ⟨by grind, by grind, by grind, Rat.mul_nonneg ha sq, hw, acc, renew⟩

/-- Apply the accumulated factor at any prefix of a trajectory. -/
theorem vertexReadyCap (v e t r p M A G P x H : Rat)
    (ready : vertexReady v e t r p M A)
    (hv : 0 < v) (he : 0 ≤ e) (ht : 0 ≤ t) (hr : 0 ≤ r)
    (res : r = e-2*v*t-3*t^2) (gain : G = (v+t)*(e-t^2)-v*e)
    (hp : 1 ≤ P) (small : P*r ≤ e)
    (hx : 0 ≤ x) (base : v*e ≤ H) (trial : (v+p)*(e-p^2) ≤ H) :
    P*(P-1)*A^2*(x*(e-(x-v)^2)-H) ≤ G := by
  obtain ⟨lower, _, ha, hz, bound, _⟩ := ready
  exact vertexCorrectedRelative v e t r G P A p _ x H hv he ht hr res gain
    hp small ha lower rfl hz bound hx base trial




private theorem vertexPowAdd (x : Rat) (a b : Nat) :
    x^(a+b) = x^a*x^b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, Rat.pow_succ, ih, Rat.pow_succ x b]
    grind

theorem vertexInvariant (M A : Nat → Rat) (n : Nat) (steps : ∀ i < n,
    M (i+1) = 3+(M i-3)*(M i)^2 ∧ A (i+1) = A i*(M i)^2) :
    (M n-3)*A 0 = (M 0-3)*A n := by
  induction n with
  | zero => rfl
  | succ i ih =>
    have h := ih (fun j hj => steps j (Nat.lt_succ_of_lt hj))
    have eq := congrArg (fun t : Rat => t*(M i)^2) h
    obtain ⟨m, a⟩ := steps i (Nat.lt_succ_self i)
    grind

/-- Monotonicity in both the initial excess and the running multiplier. -/
theorem vertexMapMono (d D f F : Rat) (hd : 0 ≤ d) (hf : 0 ≤ f)
    (ed : d ≤ D) (ef : f ≤ F) :
    f*(3+d*f)^2 ≤ F*(3+D*F)^2 := by
  have hD : 0 ≤ D := by grind
  have hF : 0 ≤ F := by grind
  have x := Rat.mul_le_mul_of_nonneg_right ed hf
  have y := Rat.mul_le_mul_of_nonneg_left ef hD
  have s := Rat.mul_nonneg hd hf
  have t := Rat.mul_nonneg hD hF
  have sq := Rat.mul_nonneg (show 0 ≤ (3+D*F)-(3+d*f) by grind)
    (show 0 ≤ (3+D*F)+(3+d*f) by grind)
  have a := Rat.mul_le_mul_of_nonneg_left
    (show (3+d*f)^2 ≤ (3+D*F)^2 by grind) hf
  have b := Rat.mul_le_mul_of_nonneg_right ef
    (Rat.pow_nonneg (n := 2) (show 0 ≤ 3+D*F by grind))
  grind

/-- With unit starting weight, outward rounding may vary at every step. -/
theorem vertexBracket (M A lo hi : Nat → Rat) (d D : Rat)
    (hd : 0 ≤ d) (hl : d ≤ M 0-3) (hu : M 0-3 ≤ D)
    (ha : A 0 = 1) (lb : lo 0 ≤ 1) (ub : 1 ≤ hi 0)
    (n : Nat) (steps : ∀ i < n,
      M (i+1) = 3+(M i-3)*(M i)^2 ∧ A (i+1) = A i*(M i)^2)
    (rounding : ∀ i < n, 0 ≤ lo i ∧
      lo (i+1) ≤ lo i*(3+d*lo i)^2 ∧
      hi i*(3+D*hi i)^2 ≤ hi (i+1)) :
    lo n ≤ A n ∧ A n ≤ hi n := by
  induction n with
  | zero => grind
  | succ i ih =>
    have prev := fun j (hj : j < i) => steps j (Nat.lt_succ_of_lt hj)
    obtain ⟨l, u⟩ := ih prev (fun j hj => rounding j (Nat.lt_succ_of_lt hj))
    obtain ⟨pos, down, up⟩ := rounding i (Nat.lt_succ_self i)
    have inv := vertexInvariant M A i prev
    have eq : 3+(M 0-3)*A i = M i := by grind
    have left := vertexMapMono _ _ _ _ hd pos hl l
    have right := vertexMapMono _ _ _ _ (by grind) (by grind) hu u
    rw [eq] at left right
    rw [(steps i (Nat.lt_succ_self i)).2]
    exact ⟨Rat.le_trans down left, Rat.le_trans right up⟩


/-- A shifted cubic minorant and the resulting accumulated multiplier. -/
theorem vertexDepth (M A : Nat → Rat) (hm : 3 ≤ M 0) (ha : 0 ≤ A 0)
    (n : Nat) (steps : ∀ i < n,
      M (i+1) = 3+(M i-3)*(M i)^2 ∧ A (i+1) = A i*(M i)^2) :
    3 ≤ M n ∧ (M 0-2)^(3^n) ≤ M n-2 ∧
    A 0*(M 0-2)^(3^n-1) ≤ A n ∧
    (M n-3)*A 0 = (M 0-3)*A n := by
  induction n with
  | zero => simp [hm]
  | succ i ih =>
    obtain ⟨h, low, acc, _⟩ := ih (fun j hj => steps j (Nat.lt_succ_of_lt hj))
    obtain ⟨m, a⟩ := steps i (Nat.lt_succ_self i)
    let x := M 0-2
    let u := x^(3^i)
    have hx : 0 ≤ x := by unfold x; grind
    have hu : 0 ≤ u := Rat.pow_nonneg hx
    have le : u ≤ M i-2 := low
    have sq : u*u ≤ (M i-2)^2 := by
      have := Rat.mul_nonneg (show 0 ≤ M i-2-u by grind) (show 0 ≤ M i-2+u by grind)
      grind
    have cube := Rat.mul_le_mul_of_nonneg_right sq hu
    have last := Rat.mul_le_mul_of_nonneg_left le
      (Rat.pow_nonneg (n := 2) (show 0 ≤ M i-2 by grind))
    have extra := Rat.mul_nonneg (show 0 ≤ M i-3 by grind) (show 0 ≤ M i-1 by grind)
    have inc := Rat.mul_nonneg (show 0 ≤ M i-3 by grind)
      (Rat.pow_nonneg (n := 2) (show 0 ≤ M i by grind))
    have mul := Rat.mul_le_mul_of_nonneg_right acc
      (Rat.pow_nonneg (n := 2) (show 0 ≤ M i by grind))
    have gain := Rat.mul_le_mul_of_nonneg_left (show u*u ≤ (M i)^2 by grind)
      (Rat.mul_nonneg ha (Rat.pow_nonneg (n := 3^i-1) hx))
    have pos : 0 < 3^i := Nat.pow_pos (by decide)
    refine ⟨by grind, ?_, ?_, ?_⟩
    · rw [show 3^(i+1) = 3^i+3^i+3^i by rw [Nat.pow_succ]; omega,
        vertexPowAdd, vertexPowAdd]
      change u*u*u ≤ _
      grind
    · rw [show 3^(i+1)-1 = 3^i-1+(3^i+3^i) by rw [Nat.pow_succ]; omega,
        vertexPowAdd, vertexPowAdd]
      change A 0*(x^(3^i-1)*(u*u)) ≤ _
      grind
    · exact vertexInvariant M A (i+1) steps

/-- Reciprocal parameters turn the budget update into simultaneous cubing.
    The multiplier identity also holds at the double root x = y = 1. -/
theorem vertexTrace (M A : Nat → Rat) (x y : Rat)
    (hxy : x*y = 1) (hm : M 0 = 1+x+y)
    (n : Nat) (steps : ∀ i < n,
      M (i+1) = 3+(M i-3)*(M i)^2 ∧ A (i+1) = A i*(M i)^2) :
    M n = 1+x^(3^n)+y^(3^n) ∧
    (x+y-2)*A n = (x^(3^n)+y^(3^n)-2)*A 0 := by
  have trace : M n = 1+x^(3^n)+y^(3^n) ∧ x^(3^n)*y^(3^n) = 1 := by
    induction n with
    | zero => simp [hm, hxy]
    | succ i ih =>
      obtain ⟨ht, hp⟩ := ih (fun j hj => steps j (Nat.lt_succ_of_lt hj))
      have cubing (a b : Rat) (h : a*b = 1) :
          3+(1+a+b-3)*(1+a+b)^2 = 1+a*a*a+b*b*b ∧
          a*a*a*(b*b*b) = 1 := by
        have h1 := congrArg (fun t : Rat => t*(a+b)) h
        have h2 := congrArg (fun t : Rat => t^3) h
        grind
      rw [(steps i (Nat.lt_succ_self i)).1, ht,
        show 3^(i+1) = 3^i+3^i+3^i by rw [Nat.pow_succ]; omega,
        vertexPowAdd, vertexPowAdd, vertexPowAdd, vertexPowAdd]
      exact cubing _ _ hp
  refine ⟨trace.1, ?_⟩
  have inv := vertexInvariant M A n steps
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

theorem quadratic76962 (x y : Rat)
    (hx : node76962.low ≤ x ∧ x ≤ node76962.high)
    (hy : node80956.low ≤ y ∧ y ≤ node80956.high)
    (t : Rat) (ht : 0 ≤ t) (hu : t ≤ 1) :
    penalty node76962 node80956 x y t + (9/10)*(t-(140769760152537/281474976710656))^2 ≤ (2498259123/10000000000) := by
  have h := majorize node76962 node80956 x y t hx hy ht hu (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  refine Rat.le_trans (Rat.add_le_add_right.mpr h) ?_
  unfold upper
  dsimp only
  rw [envelope]
  apply tangent _ _ _ _ (140769760152537/281474976710656) _ _ t ht hu <;> decide +kernel

theorem segment76962 (x y : Rat)
    (hx : node76962.low ≤ x ∧ x ≤ node76962.high)
    (hy : node80956.low ≤ y ∧ y ≤ node80956.high)
    (t : Rat) (ht : 0 ≤ t) (hu : t ≤ 1) :
    penalty node76962 node80956 x y t ≤ (2498259123/10000000000) := by
  have h := quadratic76962 x y hx hy t ht hu
  have sq := diffSq t (140769760152537/281474976710656)
  grind

theorem sample76962 (x y : Rat)
    (hx : node76962.low ≤ x ∧ x ≤ node76962.high)
    (hy : node80956.low ≤ y ∧ y ≤ node80956.high) :
    ∃ t : Rat, 0 ≤ t ∧ t ≤ 1 ∧ (1249129561/5000000000) ≤ penalty node76962 node80956 x y t := by
  refine ⟨(140769760152537/281474976710656), ?_, ?_, witness _ _ _ _ _ _ hx hy ?_ ?_ ?_ ?_ ?_⟩ <;> decide +kernel

theorem peak76962 (x y : Rat)
    (hx : node76962.low ≤ x ∧ x ≤ node76962.high)
    (hy : node80956.low ≤ y ∧ y ≤ node80956.high)
    (t : Rat) (ht : IsPeak (penalty node76962 node80956 x y) t) :
    ((140769760152537/281474976710656)-(11/1000000) < t ∧ t < (140769760152537/281474976710656)+(11/1000000)) ∧
    ∀ u, IsPeak (penalty node76962 node80956 x y) u → t = u := by
  constructor
  · obtain ⟨v, hv, hw, lower⟩ := sample76962 x y hx hy
    exact locate _ _ _ _ _ _ (quadratic76962 x y hx hy t ht.1.1 ht.1.2)
      (Rat.le_trans lower (ht.2 v hv hw)) (by decide +kernel) (by decide +kernel)
  · intro u hu
    refine uniquePeak _ ?_ t u ht hu
    intro a b ha hb
    exact midpoint _ _ _ _ _ _ hx.2 hy.1 ha hb
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem priced76962 (x y : Rat)
    (hx : node76962.low ≤ x ∧ x ≤ node76962.high)
    (hy : node80956.low ≤ y ∧ y ≤ node80956.high)
    (s l r A B k t : Rat) (hk : 0 ≤ k) (hs : 0 ≤ s ∧ s ≤ 1)
    (hl : 0 ≤ l) (hr : r ≤ 1) (hb : l ≤ t ∧ t ≤ r) :
    A+(B-A)*t+k*penalty node76962 node80956 x y t+k*(9/10)*(t-s)^2 ≤
      boxCap node76962 node80956 s l r A B k := by
  have ht := Rat.le_trans hl hb.1
  have hu := Rat.le_trans hb.2 hr
  have h := majorize node76962 node80956 x y t hx hy ht hu (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  unfold boxCap upperSlope upper
  unfold upper at h
  dsimp only at h ⊢
  rw [envelope] at h ⊢
  exact boxTangent _ _ _ _ _ _ _ _ _ _ _ _ h hk ⟨ht, hu⟩ hs hb (by decide +kernel)

theorem accuracy76962 (x y : Rat)
    (hx : node76962.low ≤ x ∧ x ≤ node76962.high)
    (hy : node80956.low ≤ y ∧ y ≤ node80956.high)
    (s l r A B k t : Rat) (hk : 0 ≤ k)
    (hl : 0 ≤ l) (hr : r ≤ 1) (hs : l ≤ s ∧ s ≤ r) (ht : l ≤ t ∧ t ≤ r)
    (hg : residual node76962 node80956 s l r A B k ≤ k*(1/2^47)) :
    A+(B-A)*t+k*penalty node76962 node80956 x y t+k*(9/10)*(t-s)^2 ≤
      A+(B-A)*s+k*penalty node76962 node80956 x y s+k*(143/10^12) := by
  have hu : 0 ≤ s ∧ s ≤ 1 := by grind
  have hv := verticalGap _ _ _ _ _ hx hy hu (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  exact Rat.le_trans (priced76962 x y hx hy s l r A B k t hk hu hl hr ht)
    (capWidth _ _ _ _ _ _ _ _ _ _ hk hv (by decide +kernel) hg)

theorem optimized76962 (x y : Rat)
    (hx : node76962.low ≤ x ∧ x ≤ node76962.high)
    (hy : node80956.low ≤ y ∧ y ≤ node80956.high)
    (l r A B k t : Rat) (hk : 0 ≤ k)
    (hl : 0 ≤ l) (hr : r ≤ 1) (ht : l ≤ t ∧ t ≤ r) :
    let s := search 48 (fun z => B-A+k*upperSlope node76962 node80956 z) l r
    (l ≤ s ∧ s ≤ r) ∧
      A+(B-A)*t+k*penalty node76962 node80956 x y t+k*(9/10)*(t-s)^2 ≤
      A+(B-A)*s+k*penalty node76962 node80956 x y s+k*(143/10^12) := by
  intro s
  have h : (l ≤ s ∧ s ≤ r) ∧ residual node76962 node80956 s l r A B k ≤ k*(1/2^47) := by
    unfold s residual upperSlope slope
    exact cubicSearch _ _ _ l r A B k hl hr (Rat.le_trans ht.1 ht.2) hk (by decide +kernel)
  exact ⟨h.1, accuracy76962 x y hx hy s l r A B k t hk hl hr h.1 ht h.2⟩

theorem sharp76962 (x y : Rat)
    (hx : node76962.low ≤ x ∧ x ≤ node76962.high)
    (hy : node80956.low ≤ y ∧ y ≤ node80956.high)
    (l r A B k t : Rat) (hk : 0 < k)
    (hl : 0 ≤ l) (hr : r ≤ 1) (ht : l ≤ t ∧ t ≤ r) :
    let s := search 48 (fun z => B-A+k*upperSlope node76962 node80956 z) l r
    A+(B-A)*s+k*penalty node76962 node80956 x y s ≤ A+(B-A)*t+k*penalty node76962 node80956 x y t →
      s-636/10^12 < t ∧ t < s+636/10^12 := by
  exact sharpContact node76962 node80956 x y _ _ _ _ l r A B k t hx hy hk hl hr ht
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun z => envelope (node76962.weight / denom node76962 node80956) (node80956.weight / denom node76962 node80956)
      (width node76962 node80956) (-node76962.low) node80956.high (node76962.err^2) (node80956.err^2) z)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem regret76962 (x y : Rat)
    (hx : node76962.low ≤ x ∧ x ≤ node76962.high)
    (hy : node80956.low ≤ y ∧ y ≤ node80956.high)
    (l r A B k t : Rat) (hk : 0 ≤ k)
    (hl : 0 ≤ l) (hr : r ≤ 1) (ht : l ≤ t ∧ t ≤ r) :
    let s := search 48 (fun z => B-A+k*upperSlope node76962 node80956 z) l r
    A+(B-A)*t+k*penalty node76962 node80956 x y t ≤
      A+(B-A)*s+k*penalty node76962 node80956 x y s+k*(910116/10^25) := by
  exact contactRegret node76962 node80956 x y _ _ _ _ l r A B k t hx hy hk hl hr ht
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun z => envelope (node76962.weight / denom node76962 node80956) (node80956.weight / denom node76962 node80956)
      (width node76962 node80956) (-node76962.low) node80956.high (node76962.err^2) (node80956.err^2) z)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem near76962 (x y : Rat)
    (hx : node76962.low ≤ x ∧ x ≤ node76962.high)
    (hy : node80956.low ≤ y ∧ y ≤ node80956.high)
    (l r A B k t : Rat) (hk : 0 < k)
    (hl : 0 ≤ l) (hr : r ≤ 1) (ht : l ≤ t ∧ t ≤ r) :
    let s := search 48 (fun z => B-A+k*upperSlope node76962 node80956 z) l r
    let f := fun z => A+(B-A)*z+k*penalty node76962 node80956 x y z
    (∀ u, l ≤ u ∧ u ≤ r → f u ≤ f t+k/10^25) →
      s-319/10^12 < t ∧ t < s+319/10^12 := by
  intro s f near
  have hk0 := Rat.le_of_lt hk
  have hs := (optimized76962 x y hx hy l r A B k t hk0 hl hr ht).1
  refine nearRadius f l r t s k hk ht hs ?_ near
    (regret76962 x y hx hy l r A B k t hk0 hl hr ht)
  intro u hu
  have h := Rat.mul_le_mul_of_nonneg_left
    (midpoint node76962 node80956 x y t u hx.2 hy.1 (by grind) (by grind)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hk0
  unfold f
  grind

theorem sharpNear76962 (x y : Rat)
    (hx : node76962.low ≤ x ∧ x ≤ node76962.high)
    (hy : node80956.low ≤ y ∧ y ≤ node80956.high)
    (l r A B k t : Rat) (hk : 0 < k)
    (hl : 0 ≤ l) (hr : r ≤ 1) (ht : l ≤ t ∧ t ≤ r) :
    let s := search 48 (fun z => B-A+k*upperSlope node76962 node80956 z) l r
    let f := fun z => A+(B-A)*z+k*penalty node76962 node80956 x y z
    (∀ u, l ≤ u ∧ u ≤ r → f u ≤ f t+k/10^25) →
      (t-s)^2 ≤ (955/(3*10^12))^2 := by
  intro s f near
  have hk0 := Rat.le_of_lt hk
  have hs := (optimized76962 x y hx hy l r A B k t hk0 hl hr ht).1
  refine sharpRadius f l r t s k hk ht hs ?_ near
    (fun u hu => regret76962 x y hx hy l r A B k u hk0 hl hr hu)
  intro j hj
  have h := Rat.mul_le_mul_of_nonneg_left
    (weighted node76962 node80956 x y t s j hj hx.2 hy.1 (by grind) (by grind)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hk0
  unfold f
  grind

theorem blend76962 (x y : Rat)
    (hx : node76962.low ≤ x ∧ x ≤ node76962.high)
    (hy : node80956.low ≤ y ∧ y ≤ node80956.high)
    (l r a b k j t : Rat) (hk : 0 ≤ k) (hj : 0 ≤ j ∧ j ≤ 1)
    (hl : 0 ≤ l) (hr : r ≤ 1) (ht : l ≤ t ∧ t ≤ r) :
    let s := search 48 (fun z => a-0+k*upperSlope node76962 node80956 z) l r
    let u := search 48 (fun z => b-0+k*upperSlope node76962 node80956 z) l r
    let v := (1-j)*s+j*u
    let price := (1-j)*a+j*b
    l ≤ v ∧ v ≤ r ∧
      k*penalty node76962 node80956 x y t+price*t ≤ k*penalty node76962 node80956 x y v+price*v+
        k*(910116/10^25)+j*(1-j)*((b-a)*(u-s)-k*(9/10)*(u-s)^2) := by
  intro s u v price
  have hs : l ≤ s ∧ s ≤ r := (optimized76962 x y hx hy l r 0 a k t hk hl hr ht).1
  have hu : l ≤ u ∧ u ≤ r := (optimized76962 x y hx hy l r 0 b k t hk hl hr ht).1
  have h0 : 0 ≤ 1-j := by grind
  have hv : l ≤ v ∧ v ≤ r := by
    have := Rat.mul_le_mul_of_nonneg_left hs.1 h0
    have := Rat.mul_le_mul_of_nonneg_left hs.2 h0
    have := Rat.mul_le_mul_of_nonneg_left hu.1 hj.1
    have := Rat.mul_le_mul_of_nonneg_left hu.2 hj.1
    unfold v
    grind
  refine ⟨hv.1, hv.2, blendRegret (fun z => k*penalty node76962 node80956 x y z)
    a b s u t j (k*(9/10)) _ hj ?_ ?_ ?_⟩
  · have h := regret76962 x y hx hy l r 0 a k t hk hl hr ht
    unfold s
    grind
  · have h := regret76962 x y hx hy l r 0 b k t hk hl hr ht
    unfold u
    grind
  · have h := Rat.mul_le_mul_of_nonneg_left
      (weighted node76962 node80956 x y s u j hj hx.2 hy.1 (by grind) (by grind)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)) hk
    grind

theorem belowWinner76962 (x y : Rat)
    (hx : node76962.low ≤ x ∧ x ≤ node76962.high)
    (hy : node80956.low ≤ y ∧ y ≤ node80956.high)
    (t : Rat) (ht : 0 ≤ t) (hu : t ≤ 1) :
    penalty node76962 node80956 x y t < (9765247/39062500) := by
  have h := segment76962 x y hx hy t ht hu
  have gap : ((2498259123/10000000000) : Rat) < (9765247/39062500) := by decide +kernel
  grind

theorem quadratic80956 (x y : Rat)
    (hx : node80956.low ≤ x ∧ x ≤ node80956.high)
    (hy : node84949.low ≤ y ∧ y ≤ node84949.high)
    (t : Rat) (ht : 0 ≤ t) (hu : t ≤ 1) :
    penalty node80956 node84949 x y t + (9/10)*(t-(139065345238841/281474976710656))^2 ≤ (2442130691/10000000000) := by
  have h := majorize node80956 node84949 x y t hx hy ht hu (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  refine Rat.le_trans (Rat.add_le_add_right.mpr h) ?_
  unfold upper
  dsimp only
  rw [envelope]
  apply tangent _ _ _ _ (139065345238841/281474976710656) _ _ t ht hu <;> decide +kernel

theorem segment80956 (x y : Rat)
    (hx : node80956.low ≤ x ∧ x ≤ node80956.high)
    (hy : node84949.low ≤ y ∧ y ≤ node84949.high)
    (t : Rat) (ht : 0 ≤ t) (hu : t ≤ 1) :
    penalty node80956 node84949 x y t ≤ (2442130691/10000000000) := by
  have h := quadratic80956 x y hx hy t ht hu
  have sq := diffSq t (139065345238841/281474976710656)
  grind

theorem sample80956 (x y : Rat)
    (hx : node80956.low ≤ x ∧ x ≤ node80956.high)
    (hy : node84949.low ≤ y ∧ y ≤ node84949.high) :
    ∃ t : Rat, 0 ≤ t ∧ t ≤ 1 ∧ (244213069/1000000000) ≤ penalty node80956 node84949 x y t := by
  refine ⟨(139065345238841/281474976710656), ?_, ?_, witness _ _ _ _ _ _ hx hy ?_ ?_ ?_ ?_ ?_⟩ <;> decide +kernel

theorem peak80956 (x y : Rat)
    (hx : node80956.low ≤ x ∧ x ≤ node80956.high)
    (hy : node84949.low ≤ y ∧ y ≤ node84949.high)
    (t : Rat) (ht : IsPeak (penalty node80956 node84949 x y) t) :
    ((139065345238841/281474976710656)-(11/1000000) < t ∧ t < (139065345238841/281474976710656)+(11/1000000)) ∧
    ∀ u, IsPeak (penalty node80956 node84949 x y) u → t = u := by
  constructor
  · obtain ⟨v, hv, hw, lower⟩ := sample80956 x y hx hy
    exact locate _ _ _ _ _ _ (quadratic80956 x y hx hy t ht.1.1 ht.1.2)
      (Rat.le_trans lower (ht.2 v hv hw)) (by decide +kernel) (by decide +kernel)
  · intro u hu
    refine uniquePeak _ ?_ t u ht hu
    intro a b ha hb
    exact midpoint _ _ _ _ _ _ hx.2 hy.1 ha hb
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem priced80956 (x y : Rat)
    (hx : node80956.low ≤ x ∧ x ≤ node80956.high)
    (hy : node84949.low ≤ y ∧ y ≤ node84949.high)
    (s l r A B k t : Rat) (hk : 0 ≤ k) (hs : 0 ≤ s ∧ s ≤ 1)
    (hl : 0 ≤ l) (hr : r ≤ 1) (hb : l ≤ t ∧ t ≤ r) :
    A+(B-A)*t+k*penalty node80956 node84949 x y t+k*(9/10)*(t-s)^2 ≤
      boxCap node80956 node84949 s l r A B k := by
  have ht := Rat.le_trans hl hb.1
  have hu := Rat.le_trans hb.2 hr
  have h := majorize node80956 node84949 x y t hx hy ht hu (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  unfold boxCap upperSlope upper
  unfold upper at h
  dsimp only at h ⊢
  rw [envelope] at h ⊢
  exact boxTangent _ _ _ _ _ _ _ _ _ _ _ _ h hk ⟨ht, hu⟩ hs hb (by decide +kernel)

theorem accuracy80956 (x y : Rat)
    (hx : node80956.low ≤ x ∧ x ≤ node80956.high)
    (hy : node84949.low ≤ y ∧ y ≤ node84949.high)
    (s l r A B k t : Rat) (hk : 0 ≤ k)
    (hl : 0 ≤ l) (hr : r ≤ 1) (hs : l ≤ s ∧ s ≤ r) (ht : l ≤ t ∧ t ≤ r)
    (hg : residual node80956 node84949 s l r A B k ≤ k*(1/2^47)) :
    A+(B-A)*t+k*penalty node80956 node84949 x y t+k*(9/10)*(t-s)^2 ≤
      A+(B-A)*s+k*penalty node80956 node84949 x y s+k*(143/10^12) := by
  have hu : 0 ≤ s ∧ s ≤ 1 := by grind
  have hv := verticalGap _ _ _ _ _ hx hy hu (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  exact Rat.le_trans (priced80956 x y hx hy s l r A B k t hk hu hl hr ht)
    (capWidth _ _ _ _ _ _ _ _ _ _ hk hv (by decide +kernel) hg)

theorem optimized80956 (x y : Rat)
    (hx : node80956.low ≤ x ∧ x ≤ node80956.high)
    (hy : node84949.low ≤ y ∧ y ≤ node84949.high)
    (l r A B k t : Rat) (hk : 0 ≤ k)
    (hl : 0 ≤ l) (hr : r ≤ 1) (ht : l ≤ t ∧ t ≤ r) :
    let s := search 48 (fun z => B-A+k*upperSlope node80956 node84949 z) l r
    (l ≤ s ∧ s ≤ r) ∧
      A+(B-A)*t+k*penalty node80956 node84949 x y t+k*(9/10)*(t-s)^2 ≤
      A+(B-A)*s+k*penalty node80956 node84949 x y s+k*(143/10^12) := by
  intro s
  have h : (l ≤ s ∧ s ≤ r) ∧ residual node80956 node84949 s l r A B k ≤ k*(1/2^47) := by
    unfold s residual upperSlope slope
    exact cubicSearch _ _ _ l r A B k hl hr (Rat.le_trans ht.1 ht.2) hk (by decide +kernel)
  exact ⟨h.1, accuracy80956 x y hx hy s l r A B k t hk hl hr h.1 ht h.2⟩

theorem sharp80956 (x y : Rat)
    (hx : node80956.low ≤ x ∧ x ≤ node80956.high)
    (hy : node84949.low ≤ y ∧ y ≤ node84949.high)
    (l r A B k t : Rat) (hk : 0 < k)
    (hl : 0 ≤ l) (hr : r ≤ 1) (ht : l ≤ t ∧ t ≤ r) :
    let s := search 48 (fun z => B-A+k*upperSlope node80956 node84949 z) l r
    A+(B-A)*s+k*penalty node80956 node84949 x y s ≤ A+(B-A)*t+k*penalty node80956 node84949 x y t →
      s-636/10^12 < t ∧ t < s+636/10^12 := by
  exact sharpContact node80956 node84949 x y _ _ _ _ l r A B k t hx hy hk hl hr ht
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun z => envelope (node80956.weight / denom node80956 node84949) (node84949.weight / denom node80956 node84949)
      (width node80956 node84949) (-node80956.low) node84949.high (node80956.err^2) (node84949.err^2) z)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem regret80956 (x y : Rat)
    (hx : node80956.low ≤ x ∧ x ≤ node80956.high)
    (hy : node84949.low ≤ y ∧ y ≤ node84949.high)
    (l r A B k t : Rat) (hk : 0 ≤ k)
    (hl : 0 ≤ l) (hr : r ≤ 1) (ht : l ≤ t ∧ t ≤ r) :
    let s := search 48 (fun z => B-A+k*upperSlope node80956 node84949 z) l r
    A+(B-A)*t+k*penalty node80956 node84949 x y t ≤
      A+(B-A)*s+k*penalty node80956 node84949 x y s+k*(910116/10^25) := by
  exact contactRegret node80956 node84949 x y _ _ _ _ l r A B k t hx hy hk hl hr ht
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun z => envelope (node80956.weight / denom node80956 node84949) (node84949.weight / denom node80956 node84949)
      (width node80956 node84949) (-node80956.low) node84949.high (node80956.err^2) (node84949.err^2) z)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem near80956 (x y : Rat)
    (hx : node80956.low ≤ x ∧ x ≤ node80956.high)
    (hy : node84949.low ≤ y ∧ y ≤ node84949.high)
    (l r A B k t : Rat) (hk : 0 < k)
    (hl : 0 ≤ l) (hr : r ≤ 1) (ht : l ≤ t ∧ t ≤ r) :
    let s := search 48 (fun z => B-A+k*upperSlope node80956 node84949 z) l r
    let f := fun z => A+(B-A)*z+k*penalty node80956 node84949 x y z
    (∀ u, l ≤ u ∧ u ≤ r → f u ≤ f t+k/10^25) →
      s-319/10^12 < t ∧ t < s+319/10^12 := by
  intro s f near
  have hk0 := Rat.le_of_lt hk
  have hs := (optimized80956 x y hx hy l r A B k t hk0 hl hr ht).1
  refine nearRadius f l r t s k hk ht hs ?_ near
    (regret80956 x y hx hy l r A B k t hk0 hl hr ht)
  intro u hu
  have h := Rat.mul_le_mul_of_nonneg_left
    (midpoint node80956 node84949 x y t u hx.2 hy.1 (by grind) (by grind)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hk0
  unfold f
  grind

theorem sharpNear80956 (x y : Rat)
    (hx : node80956.low ≤ x ∧ x ≤ node80956.high)
    (hy : node84949.low ≤ y ∧ y ≤ node84949.high)
    (l r A B k t : Rat) (hk : 0 < k)
    (hl : 0 ≤ l) (hr : r ≤ 1) (ht : l ≤ t ∧ t ≤ r) :
    let s := search 48 (fun z => B-A+k*upperSlope node80956 node84949 z) l r
    let f := fun z => A+(B-A)*z+k*penalty node80956 node84949 x y z
    (∀ u, l ≤ u ∧ u ≤ r → f u ≤ f t+k/10^25) →
      (t-s)^2 ≤ (955/(3*10^12))^2 := by
  intro s f near
  have hk0 := Rat.le_of_lt hk
  have hs := (optimized80956 x y hx hy l r A B k t hk0 hl hr ht).1
  refine sharpRadius f l r t s k hk ht hs ?_ near
    (fun u hu => regret80956 x y hx hy l r A B k u hk0 hl hr hu)
  intro j hj
  have h := Rat.mul_le_mul_of_nonneg_left
    (weighted node80956 node84949 x y t s j hj hx.2 hy.1 (by grind) (by grind)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hk0
  unfold f
  grind

theorem blend80956 (x y : Rat)
    (hx : node80956.low ≤ x ∧ x ≤ node80956.high)
    (hy : node84949.low ≤ y ∧ y ≤ node84949.high)
    (l r a b k j t : Rat) (hk : 0 ≤ k) (hj : 0 ≤ j ∧ j ≤ 1)
    (hl : 0 ≤ l) (hr : r ≤ 1) (ht : l ≤ t ∧ t ≤ r) :
    let s := search 48 (fun z => a-0+k*upperSlope node80956 node84949 z) l r
    let u := search 48 (fun z => b-0+k*upperSlope node80956 node84949 z) l r
    let v := (1-j)*s+j*u
    let price := (1-j)*a+j*b
    l ≤ v ∧ v ≤ r ∧
      k*penalty node80956 node84949 x y t+price*t ≤ k*penalty node80956 node84949 x y v+price*v+
        k*(910116/10^25)+j*(1-j)*((b-a)*(u-s)-k*(9/10)*(u-s)^2) := by
  intro s u v price
  have hs : l ≤ s ∧ s ≤ r := (optimized80956 x y hx hy l r 0 a k t hk hl hr ht).1
  have hu : l ≤ u ∧ u ≤ r := (optimized80956 x y hx hy l r 0 b k t hk hl hr ht).1
  have h0 : 0 ≤ 1-j := by grind
  have hv : l ≤ v ∧ v ≤ r := by
    have := Rat.mul_le_mul_of_nonneg_left hs.1 h0
    have := Rat.mul_le_mul_of_nonneg_left hs.2 h0
    have := Rat.mul_le_mul_of_nonneg_left hu.1 hj.1
    have := Rat.mul_le_mul_of_nonneg_left hu.2 hj.1
    unfold v
    grind
  refine ⟨hv.1, hv.2, blendRegret (fun z => k*penalty node80956 node84949 x y z)
    a b s u t j (k*(9/10)) _ hj ?_ ?_ ?_⟩
  · have h := regret80956 x y hx hy l r 0 a k t hk hl hr ht
    unfold s
    grind
  · have h := regret80956 x y hx hy l r 0 b k t hk hl hr ht
    unfold u
    grind
  · have h := Rat.mul_le_mul_of_nonneg_left
      (weighted node80956 node84949 x y s u j hj hx.2 hy.1 (by grind) (by grind)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)) hk
    grind

theorem belowWinner80956 (x y : Rat)
    (hx : node80956.low ≤ x ∧ x ≤ node80956.high)
    (hy : node84949.low ≤ y ∧ y ≤ node84949.high)
    (t : Rat) (ht : 0 ≤ t) (hu : t ≤ 1) :
    penalty node80956 node84949 x y t < (9765247/39062500) := by
  have h := segment80956 x y hx hy t ht hu
  have gap : ((2442130691/10000000000) : Rat) < (9765247/39062500) := by decide +kernel
  grind

theorem quadratic84949 (x y : Rat)
    (hx : node84949.low ≤ x ∧ x ≤ node84949.high)
    (hy : node88941.low ≤ y ∧ y ≤ node88941.high)
    (t : Rat) (ht : 0 ≤ t) (hu : t ≤ 1) :
    penalty node84949 node88941 x y t + (9/10)*(t-(140744501193203/281474976710656))^2 ≤ (1249951617/5000000000) := by
  have h := majorize node84949 node88941 x y t hx hy ht hu (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  refine Rat.le_trans (Rat.add_le_add_right.mpr h) ?_
  unfold upper
  dsimp only
  rw [envelope]
  apply tangent _ _ _ _ (140744501193203/281474976710656) _ _ t ht hu <;> decide +kernel

theorem segment84949 (x y : Rat)
    (hx : node84949.low ≤ x ∧ x ≤ node84949.high)
    (hy : node88941.low ≤ y ∧ y ≤ node88941.high)
    (t : Rat) (ht : 0 ≤ t) (hu : t ≤ 1) :
    penalty node84949 node88941 x y t ≤ (1249951617/5000000000) := by
  have h := quadratic84949 x y hx hy t ht hu
  have sq := diffSq t (140744501193203/281474976710656)
  grind

theorem sample84949 (x y : Rat)
    (hx : node84949.low ≤ x ∧ x ≤ node84949.high)
    (hy : node88941.low ≤ y ∧ y ≤ node88941.high) :
    ∃ t : Rat, 0 ≤ t ∧ t ≤ 1 ∧ (9765247/39062500) ≤ penalty node84949 node88941 x y t := by
  refine ⟨(140744501193203/281474976710656), ?_, ?_, witness _ _ _ _ _ _ hx hy ?_ ?_ ?_ ?_ ?_⟩ <;> decide +kernel

theorem peak84949 (x y : Rat)
    (hx : node84949.low ≤ x ∧ x ≤ node84949.high)
    (hy : node88941.low ≤ y ∧ y ≤ node88941.high)
    (t : Rat) (ht : IsPeak (penalty node84949 node88941 x y) t) :
    ((140744501193203/281474976710656)-(3/200000) < t ∧ t < (140744501193203/281474976710656)+(3/200000)) ∧
    ∀ u, IsPeak (penalty node84949 node88941 x y) u → t = u := by
  constructor
  · obtain ⟨v, hv, hw, lower⟩ := sample84949 x y hx hy
    exact locate _ _ _ _ _ _ (quadratic84949 x y hx hy t ht.1.1 ht.1.2)
      (Rat.le_trans lower (ht.2 v hv hw)) (by decide +kernel) (by decide +kernel)
  · intro u hu
    refine uniquePeak _ ?_ t u ht hu
    intro a b ha hb
    exact midpoint _ _ _ _ _ _ hx.2 hy.1 ha hb
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem priced84949 (x y : Rat)
    (hx : node84949.low ≤ x ∧ x ≤ node84949.high)
    (hy : node88941.low ≤ y ∧ y ≤ node88941.high)
    (s l r A B k t : Rat) (hk : 0 ≤ k) (hs : 0 ≤ s ∧ s ≤ 1)
    (hl : 0 ≤ l) (hr : r ≤ 1) (hb : l ≤ t ∧ t ≤ r) :
    A+(B-A)*t+k*penalty node84949 node88941 x y t+k*(9/10)*(t-s)^2 ≤
      boxCap node84949 node88941 s l r A B k := by
  have ht := Rat.le_trans hl hb.1
  have hu := Rat.le_trans hb.2 hr
  have h := majorize node84949 node88941 x y t hx hy ht hu (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  unfold boxCap upperSlope upper
  unfold upper at h
  dsimp only at h ⊢
  rw [envelope] at h ⊢
  exact boxTangent _ _ _ _ _ _ _ _ _ _ _ _ h hk ⟨ht, hu⟩ hs hb (by decide +kernel)

theorem accuracy84949 (x y : Rat)
    (hx : node84949.low ≤ x ∧ x ≤ node84949.high)
    (hy : node88941.low ≤ y ∧ y ≤ node88941.high)
    (s l r A B k t : Rat) (hk : 0 ≤ k)
    (hl : 0 ≤ l) (hr : r ≤ 1) (hs : l ≤ s ∧ s ≤ r) (ht : l ≤ t ∧ t ≤ r)
    (hg : residual node84949 node88941 s l r A B k ≤ k*(1/2^47)) :
    A+(B-A)*t+k*penalty node84949 node88941 x y t+k*(9/10)*(t-s)^2 ≤
      A+(B-A)*s+k*penalty node84949 node88941 x y s+k*(143/10^12) := by
  have hu : 0 ≤ s ∧ s ≤ 1 := by grind
  have hv := verticalGap _ _ _ _ _ hx hy hu (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  exact Rat.le_trans (priced84949 x y hx hy s l r A B k t hk hu hl hr ht)
    (capWidth _ _ _ _ _ _ _ _ _ _ hk hv (by decide +kernel) hg)

theorem optimized84949 (x y : Rat)
    (hx : node84949.low ≤ x ∧ x ≤ node84949.high)
    (hy : node88941.low ≤ y ∧ y ≤ node88941.high)
    (l r A B k t : Rat) (hk : 0 ≤ k)
    (hl : 0 ≤ l) (hr : r ≤ 1) (ht : l ≤ t ∧ t ≤ r) :
    let s := search 48 (fun z => B-A+k*upperSlope node84949 node88941 z) l r
    (l ≤ s ∧ s ≤ r) ∧
      A+(B-A)*t+k*penalty node84949 node88941 x y t+k*(9/10)*(t-s)^2 ≤
      A+(B-A)*s+k*penalty node84949 node88941 x y s+k*(143/10^12) := by
  intro s
  have h : (l ≤ s ∧ s ≤ r) ∧ residual node84949 node88941 s l r A B k ≤ k*(1/2^47) := by
    unfold s residual upperSlope slope
    exact cubicSearch _ _ _ l r A B k hl hr (Rat.le_trans ht.1 ht.2) hk (by decide +kernel)
  exact ⟨h.1, accuracy84949 x y hx hy s l r A B k t hk hl hr h.1 ht h.2⟩

theorem sharp84949 (x y : Rat)
    (hx : node84949.low ≤ x ∧ x ≤ node84949.high)
    (hy : node88941.low ≤ y ∧ y ≤ node88941.high)
    (l r A B k t : Rat) (hk : 0 < k)
    (hl : 0 ≤ l) (hr : r ≤ 1) (ht : l ≤ t ∧ t ≤ r) :
    let s := search 48 (fun z => B-A+k*upperSlope node84949 node88941 z) l r
    A+(B-A)*s+k*penalty node84949 node88941 x y s ≤ A+(B-A)*t+k*penalty node84949 node88941 x y t →
      s-636/10^12 < t ∧ t < s+636/10^12 := by
  exact sharpContact node84949 node88941 x y _ _ _ _ l r A B k t hx hy hk hl hr ht
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun z => envelope (node84949.weight / denom node84949 node88941) (node88941.weight / denom node84949 node88941)
      (width node84949 node88941) (-node84949.low) node88941.high (node84949.err^2) (node88941.err^2) z)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem regret84949 (x y : Rat)
    (hx : node84949.low ≤ x ∧ x ≤ node84949.high)
    (hy : node88941.low ≤ y ∧ y ≤ node88941.high)
    (l r A B k t : Rat) (hk : 0 ≤ k)
    (hl : 0 ≤ l) (hr : r ≤ 1) (ht : l ≤ t ∧ t ≤ r) :
    let s := search 48 (fun z => B-A+k*upperSlope node84949 node88941 z) l r
    A+(B-A)*t+k*penalty node84949 node88941 x y t ≤
      A+(B-A)*s+k*penalty node84949 node88941 x y s+k*(910116/10^25) := by
  exact contactRegret node84949 node88941 x y _ _ _ _ l r A B k t hx hy hk hl hr ht
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun z => envelope (node84949.weight / denom node84949 node88941) (node88941.weight / denom node84949 node88941)
      (width node84949 node88941) (-node84949.low) node88941.high (node84949.err^2) (node88941.err^2) z)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem near84949 (x y : Rat)
    (hx : node84949.low ≤ x ∧ x ≤ node84949.high)
    (hy : node88941.low ≤ y ∧ y ≤ node88941.high)
    (l r A B k t : Rat) (hk : 0 < k)
    (hl : 0 ≤ l) (hr : r ≤ 1) (ht : l ≤ t ∧ t ≤ r) :
    let s := search 48 (fun z => B-A+k*upperSlope node84949 node88941 z) l r
    let f := fun z => A+(B-A)*z+k*penalty node84949 node88941 x y z
    (∀ u, l ≤ u ∧ u ≤ r → f u ≤ f t+k/10^25) →
      s-319/10^12 < t ∧ t < s+319/10^12 := by
  intro s f near
  have hk0 := Rat.le_of_lt hk
  have hs := (optimized84949 x y hx hy l r A B k t hk0 hl hr ht).1
  refine nearRadius f l r t s k hk ht hs ?_ near
    (regret84949 x y hx hy l r A B k t hk0 hl hr ht)
  intro u hu
  have h := Rat.mul_le_mul_of_nonneg_left
    (midpoint node84949 node88941 x y t u hx.2 hy.1 (by grind) (by grind)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hk0
  unfold f
  grind

theorem sharpNear84949 (x y : Rat)
    (hx : node84949.low ≤ x ∧ x ≤ node84949.high)
    (hy : node88941.low ≤ y ∧ y ≤ node88941.high)
    (l r A B k t : Rat) (hk : 0 < k)
    (hl : 0 ≤ l) (hr : r ≤ 1) (ht : l ≤ t ∧ t ≤ r) :
    let s := search 48 (fun z => B-A+k*upperSlope node84949 node88941 z) l r
    let f := fun z => A+(B-A)*z+k*penalty node84949 node88941 x y z
    (∀ u, l ≤ u ∧ u ≤ r → f u ≤ f t+k/10^25) →
      (t-s)^2 ≤ (955/(3*10^12))^2 := by
  intro s f near
  have hk0 := Rat.le_of_lt hk
  have hs := (optimized84949 x y hx hy l r A B k t hk0 hl hr ht).1
  refine sharpRadius f l r t s k hk ht hs ?_ near
    (fun u hu => regret84949 x y hx hy l r A B k u hk0 hl hr hu)
  intro j hj
  have h := Rat.mul_le_mul_of_nonneg_left
    (weighted node84949 node88941 x y t s j hj hx.2 hy.1 (by grind) (by grind)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hk0
  unfold f
  grind

theorem blend84949 (x y : Rat)
    (hx : node84949.low ≤ x ∧ x ≤ node84949.high)
    (hy : node88941.low ≤ y ∧ y ≤ node88941.high)
    (l r a b k j t : Rat) (hk : 0 ≤ k) (hj : 0 ≤ j ∧ j ≤ 1)
    (hl : 0 ≤ l) (hr : r ≤ 1) (ht : l ≤ t ∧ t ≤ r) :
    let s := search 48 (fun z => a-0+k*upperSlope node84949 node88941 z) l r
    let u := search 48 (fun z => b-0+k*upperSlope node84949 node88941 z) l r
    let v := (1-j)*s+j*u
    let price := (1-j)*a+j*b
    l ≤ v ∧ v ≤ r ∧
      k*penalty node84949 node88941 x y t+price*t ≤ k*penalty node84949 node88941 x y v+price*v+
        k*(910116/10^25)+j*(1-j)*((b-a)*(u-s)-k*(9/10)*(u-s)^2) := by
  intro s u v price
  have hs : l ≤ s ∧ s ≤ r := (optimized84949 x y hx hy l r 0 a k t hk hl hr ht).1
  have hu : l ≤ u ∧ u ≤ r := (optimized84949 x y hx hy l r 0 b k t hk hl hr ht).1
  have h0 : 0 ≤ 1-j := by grind
  have hv : l ≤ v ∧ v ≤ r := by
    have := Rat.mul_le_mul_of_nonneg_left hs.1 h0
    have := Rat.mul_le_mul_of_nonneg_left hs.2 h0
    have := Rat.mul_le_mul_of_nonneg_left hu.1 hj.1
    have := Rat.mul_le_mul_of_nonneg_left hu.2 hj.1
    unfold v
    grind
  refine ⟨hv.1, hv.2, blendRegret (fun z => k*penalty node84949 node88941 x y z)
    a b s u t j (k*(9/10)) _ hj ?_ ?_ ?_⟩
  · have h := regret84949 x y hx hy l r 0 a k t hk hl hr ht
    unfold s
    grind
  · have h := regret84949 x y hx hy l r 0 b k t hk hl hr ht
    unfold u
    grind
  · have h := Rat.mul_le_mul_of_nonneg_left
      (weighted node84949 node88941 x y s u j hj hx.2 hy.1 (by grind) (by grind)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)) hk
    grind

theorem quadratic88941 (x y : Rat)
    (hx : node88941.low ≤ x ∧ x ≤ node88941.high)
    (hy : node92933.low ≤ y ∧ y ≤ node92933.high)
    (t : Rat) (ht : 0 ≤ t) (hu : t ≤ 1) :
    penalty node88941 node92933 x y t + (9/10)*(t-(139758762716449/281474976710656))^2 ≤ (616276333/2500000000) := by
  have h := majorize node88941 node92933 x y t hx hy ht hu (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  refine Rat.le_trans (Rat.add_le_add_right.mpr h) ?_
  unfold upper
  dsimp only
  rw [envelope]
  apply tangent _ _ _ _ (139758762716449/281474976710656) _ _ t ht hu <;> decide +kernel

theorem segment88941 (x y : Rat)
    (hx : node88941.low ≤ x ∧ x ≤ node88941.high)
    (hy : node92933.low ≤ y ∧ y ≤ node92933.high)
    (t : Rat) (ht : 0 ≤ t) (hu : t ≤ 1) :
    penalty node88941 node92933 x y t ≤ (616276333/2500000000) := by
  have h := quadratic88941 x y hx hy t ht hu
  have sq := diffSq t (139758762716449/281474976710656)
  grind

theorem sample88941 (x y : Rat)
    (hx : node88941.low ≤ x ∧ x ≤ node88941.high)
    (hy : node92933.low ≤ y ∧ y ≤ node92933.high) :
    ∃ t : Rat, 0 ≤ t ∧ t ≤ 1 ∧ (2465105331/10000000000) ≤ penalty node88941 node92933 x y t := by
  refine ⟨(139758762716449/281474976710656), ?_, ?_, witness _ _ _ _ _ _ hx hy ?_ ?_ ?_ ?_ ?_⟩ <;> decide +kernel

theorem peak88941 (x y : Rat)
    (hx : node88941.low ≤ x ∧ x ≤ node88941.high)
    (hy : node92933.low ≤ y ∧ y ≤ node92933.high)
    (t : Rat) (ht : IsPeak (penalty node88941 node92933 x y) t) :
    ((139758762716449/281474976710656)-(11/1000000) < t ∧ t < (139758762716449/281474976710656)+(11/1000000)) ∧
    ∀ u, IsPeak (penalty node88941 node92933 x y) u → t = u := by
  constructor
  · obtain ⟨v, hv, hw, lower⟩ := sample88941 x y hx hy
    exact locate _ _ _ _ _ _ (quadratic88941 x y hx hy t ht.1.1 ht.1.2)
      (Rat.le_trans lower (ht.2 v hv hw)) (by decide +kernel) (by decide +kernel)
  · intro u hu
    refine uniquePeak _ ?_ t u ht hu
    intro a b ha hb
    exact midpoint _ _ _ _ _ _ hx.2 hy.1 ha hb
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem priced88941 (x y : Rat)
    (hx : node88941.low ≤ x ∧ x ≤ node88941.high)
    (hy : node92933.low ≤ y ∧ y ≤ node92933.high)
    (s l r A B k t : Rat) (hk : 0 ≤ k) (hs : 0 ≤ s ∧ s ≤ 1)
    (hl : 0 ≤ l) (hr : r ≤ 1) (hb : l ≤ t ∧ t ≤ r) :
    A+(B-A)*t+k*penalty node88941 node92933 x y t+k*(9/10)*(t-s)^2 ≤
      boxCap node88941 node92933 s l r A B k := by
  have ht := Rat.le_trans hl hb.1
  have hu := Rat.le_trans hb.2 hr
  have h := majorize node88941 node92933 x y t hx hy ht hu (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  unfold boxCap upperSlope upper
  unfold upper at h
  dsimp only at h ⊢
  rw [envelope] at h ⊢
  exact boxTangent _ _ _ _ _ _ _ _ _ _ _ _ h hk ⟨ht, hu⟩ hs hb (by decide +kernel)

theorem accuracy88941 (x y : Rat)
    (hx : node88941.low ≤ x ∧ x ≤ node88941.high)
    (hy : node92933.low ≤ y ∧ y ≤ node92933.high)
    (s l r A B k t : Rat) (hk : 0 ≤ k)
    (hl : 0 ≤ l) (hr : r ≤ 1) (hs : l ≤ s ∧ s ≤ r) (ht : l ≤ t ∧ t ≤ r)
    (hg : residual node88941 node92933 s l r A B k ≤ k*(1/2^47)) :
    A+(B-A)*t+k*penalty node88941 node92933 x y t+k*(9/10)*(t-s)^2 ≤
      A+(B-A)*s+k*penalty node88941 node92933 x y s+k*(143/10^12) := by
  have hu : 0 ≤ s ∧ s ≤ 1 := by grind
  have hv := verticalGap _ _ _ _ _ hx hy hu (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  exact Rat.le_trans (priced88941 x y hx hy s l r A B k t hk hu hl hr ht)
    (capWidth _ _ _ _ _ _ _ _ _ _ hk hv (by decide +kernel) hg)

theorem optimized88941 (x y : Rat)
    (hx : node88941.low ≤ x ∧ x ≤ node88941.high)
    (hy : node92933.low ≤ y ∧ y ≤ node92933.high)
    (l r A B k t : Rat) (hk : 0 ≤ k)
    (hl : 0 ≤ l) (hr : r ≤ 1) (ht : l ≤ t ∧ t ≤ r) :
    let s := search 48 (fun z => B-A+k*upperSlope node88941 node92933 z) l r
    (l ≤ s ∧ s ≤ r) ∧
      A+(B-A)*t+k*penalty node88941 node92933 x y t+k*(9/10)*(t-s)^2 ≤
      A+(B-A)*s+k*penalty node88941 node92933 x y s+k*(143/10^12) := by
  intro s
  have h : (l ≤ s ∧ s ≤ r) ∧ residual node88941 node92933 s l r A B k ≤ k*(1/2^47) := by
    unfold s residual upperSlope slope
    exact cubicSearch _ _ _ l r A B k hl hr (Rat.le_trans ht.1 ht.2) hk (by decide +kernel)
  exact ⟨h.1, accuracy88941 x y hx hy s l r A B k t hk hl hr h.1 ht h.2⟩

theorem sharp88941 (x y : Rat)
    (hx : node88941.low ≤ x ∧ x ≤ node88941.high)
    (hy : node92933.low ≤ y ∧ y ≤ node92933.high)
    (l r A B k t : Rat) (hk : 0 < k)
    (hl : 0 ≤ l) (hr : r ≤ 1) (ht : l ≤ t ∧ t ≤ r) :
    let s := search 48 (fun z => B-A+k*upperSlope node88941 node92933 z) l r
    A+(B-A)*s+k*penalty node88941 node92933 x y s ≤ A+(B-A)*t+k*penalty node88941 node92933 x y t →
      s-636/10^12 < t ∧ t < s+636/10^12 := by
  exact sharpContact node88941 node92933 x y _ _ _ _ l r A B k t hx hy hk hl hr ht
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun z => envelope (node88941.weight / denom node88941 node92933) (node92933.weight / denom node88941 node92933)
      (width node88941 node92933) (-node88941.low) node92933.high (node88941.err^2) (node92933.err^2) z)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem regret88941 (x y : Rat)
    (hx : node88941.low ≤ x ∧ x ≤ node88941.high)
    (hy : node92933.low ≤ y ∧ y ≤ node92933.high)
    (l r A B k t : Rat) (hk : 0 ≤ k)
    (hl : 0 ≤ l) (hr : r ≤ 1) (ht : l ≤ t ∧ t ≤ r) :
    let s := search 48 (fun z => B-A+k*upperSlope node88941 node92933 z) l r
    A+(B-A)*t+k*penalty node88941 node92933 x y t ≤
      A+(B-A)*s+k*penalty node88941 node92933 x y s+k*(910116/10^25) := by
  exact contactRegret node88941 node92933 x y _ _ _ _ l r A B k t hx hy hk hl hr ht
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun z => envelope (node88941.weight / denom node88941 node92933) (node92933.weight / denom node88941 node92933)
      (width node88941 node92933) (-node88941.low) node92933.high (node88941.err^2) (node92933.err^2) z)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem near88941 (x y : Rat)
    (hx : node88941.low ≤ x ∧ x ≤ node88941.high)
    (hy : node92933.low ≤ y ∧ y ≤ node92933.high)
    (l r A B k t : Rat) (hk : 0 < k)
    (hl : 0 ≤ l) (hr : r ≤ 1) (ht : l ≤ t ∧ t ≤ r) :
    let s := search 48 (fun z => B-A+k*upperSlope node88941 node92933 z) l r
    let f := fun z => A+(B-A)*z+k*penalty node88941 node92933 x y z
    (∀ u, l ≤ u ∧ u ≤ r → f u ≤ f t+k/10^25) →
      s-319/10^12 < t ∧ t < s+319/10^12 := by
  intro s f near
  have hk0 := Rat.le_of_lt hk
  have hs := (optimized88941 x y hx hy l r A B k t hk0 hl hr ht).1
  refine nearRadius f l r t s k hk ht hs ?_ near
    (regret88941 x y hx hy l r A B k t hk0 hl hr ht)
  intro u hu
  have h := Rat.mul_le_mul_of_nonneg_left
    (midpoint node88941 node92933 x y t u hx.2 hy.1 (by grind) (by grind)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hk0
  unfold f
  grind

theorem sharpNear88941 (x y : Rat)
    (hx : node88941.low ≤ x ∧ x ≤ node88941.high)
    (hy : node92933.low ≤ y ∧ y ≤ node92933.high)
    (l r A B k t : Rat) (hk : 0 < k)
    (hl : 0 ≤ l) (hr : r ≤ 1) (ht : l ≤ t ∧ t ≤ r) :
    let s := search 48 (fun z => B-A+k*upperSlope node88941 node92933 z) l r
    let f := fun z => A+(B-A)*z+k*penalty node88941 node92933 x y z
    (∀ u, l ≤ u ∧ u ≤ r → f u ≤ f t+k/10^25) →
      (t-s)^2 ≤ (955/(3*10^12))^2 := by
  intro s f near
  have hk0 := Rat.le_of_lt hk
  have hs := (optimized88941 x y hx hy l r A B k t hk0 hl hr ht).1
  refine sharpRadius f l r t s k hk ht hs ?_ near
    (fun u hu => regret88941 x y hx hy l r A B k u hk0 hl hr hu)
  intro j hj
  have h := Rat.mul_le_mul_of_nonneg_left
    (weighted node88941 node92933 x y t s j hj hx.2 hy.1 (by grind) (by grind)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hk0
  unfold f
  grind

theorem blend88941 (x y : Rat)
    (hx : node88941.low ≤ x ∧ x ≤ node88941.high)
    (hy : node92933.low ≤ y ∧ y ≤ node92933.high)
    (l r a b k j t : Rat) (hk : 0 ≤ k) (hj : 0 ≤ j ∧ j ≤ 1)
    (hl : 0 ≤ l) (hr : r ≤ 1) (ht : l ≤ t ∧ t ≤ r) :
    let s := search 48 (fun z => a-0+k*upperSlope node88941 node92933 z) l r
    let u := search 48 (fun z => b-0+k*upperSlope node88941 node92933 z) l r
    let v := (1-j)*s+j*u
    let price := (1-j)*a+j*b
    l ≤ v ∧ v ≤ r ∧
      k*penalty node88941 node92933 x y t+price*t ≤ k*penalty node88941 node92933 x y v+price*v+
        k*(910116/10^25)+j*(1-j)*((b-a)*(u-s)-k*(9/10)*(u-s)^2) := by
  intro s u v price
  have hs : l ≤ s ∧ s ≤ r := (optimized88941 x y hx hy l r 0 a k t hk hl hr ht).1
  have hu : l ≤ u ∧ u ≤ r := (optimized88941 x y hx hy l r 0 b k t hk hl hr ht).1
  have h0 : 0 ≤ 1-j := by grind
  have hv : l ≤ v ∧ v ≤ r := by
    have := Rat.mul_le_mul_of_nonneg_left hs.1 h0
    have := Rat.mul_le_mul_of_nonneg_left hs.2 h0
    have := Rat.mul_le_mul_of_nonneg_left hu.1 hj.1
    have := Rat.mul_le_mul_of_nonneg_left hu.2 hj.1
    unfold v
    grind
  refine ⟨hv.1, hv.2, blendRegret (fun z => k*penalty node88941 node92933 x y z)
    a b s u t j (k*(9/10)) _ hj ?_ ?_ ?_⟩
  · have h := regret88941 x y hx hy l r 0 a k t hk hl hr ht
    unfold s
    grind
  · have h := regret88941 x y hx hy l r 0 b k t hk hl hr ht
    unfold u
    grind
  · have h := Rat.mul_le_mul_of_nonneg_left
      (weighted node88941 node92933 x y s u j hj hx.2 hy.1 (by grind) (by grind)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)) hk
    grind

theorem belowWinner88941 (x y : Rat)
    (hx : node88941.low ≤ x ∧ x ≤ node88941.high)
    (hy : node92933.low ≤ y ∧ y ≤ node92933.high)
    (t : Rat) (ht : 0 ≤ t) (hu : t ≤ 1) :
    penalty node88941 node92933 x y t < (9765247/39062500) := by
  have h := segment88941 x y hx hy t ht hu
  have gap : ((616276333/2500000000) : Rat) < (9765247/39062500) := by decide +kernel
  grind

theorem quadratic92933 (x y : Rat)
    (hx : node92933.low ≤ x ∧ x ≤ node92933.high)
    (hy : node96924.low ≤ y ∧ y ≤ node96924.high)
    (t : Rat) (ht : 0 ≤ t) (hu : t ≤ 1) :
    penalty node92933 node96924 x y t + (9/10)*(t-(142094963966021/281474976710656))^2 ≤ (2452820919/10000000000) := by
  have h := majorize node92933 node96924 x y t hx hy ht hu (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  refine Rat.le_trans (Rat.add_le_add_right.mpr h) ?_
  unfold upper
  dsimp only
  rw [envelope]
  apply tangent _ _ _ _ (142094963966021/281474976710656) _ _ t ht hu <;> decide +kernel

theorem segment92933 (x y : Rat)
    (hx : node92933.low ≤ x ∧ x ≤ node92933.high)
    (hy : node96924.low ≤ y ∧ y ≤ node96924.high)
    (t : Rat) (ht : 0 ≤ t) (hu : t ≤ 1) :
    penalty node92933 node96924 x y t ≤ (2452820919/10000000000) := by
  have h := quadratic92933 x y hx hy t ht hu
  have sq := diffSq t (142094963966021/281474976710656)
  grind

theorem sample92933 (x y : Rat)
    (hx : node92933.low ≤ x ∧ x ≤ node92933.high)
    (hy : node96924.low ≤ y ∧ y ≤ node96924.high) :
    ∃ t : Rat, 0 ≤ t ∧ t ≤ 1 ∧ (1226410459/5000000000) ≤ penalty node92933 node96924 x y t := by
  refine ⟨(142094963966021/281474976710656), ?_, ?_, witness _ _ _ _ _ _ hx hy ?_ ?_ ?_ ?_ ?_⟩ <;> decide +kernel

theorem peak92933 (x y : Rat)
    (hx : node92933.low ≤ x ∧ x ≤ node92933.high)
    (hy : node96924.low ≤ y ∧ y ≤ node96924.high)
    (t : Rat) (ht : IsPeak (penalty node92933 node96924 x y) t) :
    ((142094963966021/281474976710656)-(11/1000000) < t ∧ t < (142094963966021/281474976710656)+(11/1000000)) ∧
    ∀ u, IsPeak (penalty node92933 node96924 x y) u → t = u := by
  constructor
  · obtain ⟨v, hv, hw, lower⟩ := sample92933 x y hx hy
    exact locate _ _ _ _ _ _ (quadratic92933 x y hx hy t ht.1.1 ht.1.2)
      (Rat.le_trans lower (ht.2 v hv hw)) (by decide +kernel) (by decide +kernel)
  · intro u hu
    refine uniquePeak _ ?_ t u ht hu
    intro a b ha hb
    exact midpoint _ _ _ _ _ _ hx.2 hy.1 ha hb
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem priced92933 (x y : Rat)
    (hx : node92933.low ≤ x ∧ x ≤ node92933.high)
    (hy : node96924.low ≤ y ∧ y ≤ node96924.high)
    (s l r A B k t : Rat) (hk : 0 ≤ k) (hs : 0 ≤ s ∧ s ≤ 1)
    (hl : 0 ≤ l) (hr : r ≤ 1) (hb : l ≤ t ∧ t ≤ r) :
    A+(B-A)*t+k*penalty node92933 node96924 x y t+k*(9/10)*(t-s)^2 ≤
      boxCap node92933 node96924 s l r A B k := by
  have ht := Rat.le_trans hl hb.1
  have hu := Rat.le_trans hb.2 hr
  have h := majorize node92933 node96924 x y t hx hy ht hu (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  unfold boxCap upperSlope upper
  unfold upper at h
  dsimp only at h ⊢
  rw [envelope] at h ⊢
  exact boxTangent _ _ _ _ _ _ _ _ _ _ _ _ h hk ⟨ht, hu⟩ hs hb (by decide +kernel)

theorem accuracy92933 (x y : Rat)
    (hx : node92933.low ≤ x ∧ x ≤ node92933.high)
    (hy : node96924.low ≤ y ∧ y ≤ node96924.high)
    (s l r A B k t : Rat) (hk : 0 ≤ k)
    (hl : 0 ≤ l) (hr : r ≤ 1) (hs : l ≤ s ∧ s ≤ r) (ht : l ≤ t ∧ t ≤ r)
    (hg : residual node92933 node96924 s l r A B k ≤ k*(1/2^47)) :
    A+(B-A)*t+k*penalty node92933 node96924 x y t+k*(9/10)*(t-s)^2 ≤
      A+(B-A)*s+k*penalty node92933 node96924 x y s+k*(143/10^12) := by
  have hu : 0 ≤ s ∧ s ≤ 1 := by grind
  have hv := verticalGap _ _ _ _ _ hx hy hu (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  exact Rat.le_trans (priced92933 x y hx hy s l r A B k t hk hu hl hr ht)
    (capWidth _ _ _ _ _ _ _ _ _ _ hk hv (by decide +kernel) hg)

theorem optimized92933 (x y : Rat)
    (hx : node92933.low ≤ x ∧ x ≤ node92933.high)
    (hy : node96924.low ≤ y ∧ y ≤ node96924.high)
    (l r A B k t : Rat) (hk : 0 ≤ k)
    (hl : 0 ≤ l) (hr : r ≤ 1) (ht : l ≤ t ∧ t ≤ r) :
    let s := search 48 (fun z => B-A+k*upperSlope node92933 node96924 z) l r
    (l ≤ s ∧ s ≤ r) ∧
      A+(B-A)*t+k*penalty node92933 node96924 x y t+k*(9/10)*(t-s)^2 ≤
      A+(B-A)*s+k*penalty node92933 node96924 x y s+k*(143/10^12) := by
  intro s
  have h : (l ≤ s ∧ s ≤ r) ∧ residual node92933 node96924 s l r A B k ≤ k*(1/2^47) := by
    unfold s residual upperSlope slope
    exact cubicSearch _ _ _ l r A B k hl hr (Rat.le_trans ht.1 ht.2) hk (by decide +kernel)
  exact ⟨h.1, accuracy92933 x y hx hy s l r A B k t hk hl hr h.1 ht h.2⟩

theorem sharp92933 (x y : Rat)
    (hx : node92933.low ≤ x ∧ x ≤ node92933.high)
    (hy : node96924.low ≤ y ∧ y ≤ node96924.high)
    (l r A B k t : Rat) (hk : 0 < k)
    (hl : 0 ≤ l) (hr : r ≤ 1) (ht : l ≤ t ∧ t ≤ r) :
    let s := search 48 (fun z => B-A+k*upperSlope node92933 node96924 z) l r
    A+(B-A)*s+k*penalty node92933 node96924 x y s ≤ A+(B-A)*t+k*penalty node92933 node96924 x y t →
      s-636/10^12 < t ∧ t < s+636/10^12 := by
  exact sharpContact node92933 node96924 x y _ _ _ _ l r A B k t hx hy hk hl hr ht
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun z => envelope (node92933.weight / denom node92933 node96924) (node96924.weight / denom node92933 node96924)
      (width node92933 node96924) (-node92933.low) node96924.high (node92933.err^2) (node96924.err^2) z)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem regret92933 (x y : Rat)
    (hx : node92933.low ≤ x ∧ x ≤ node92933.high)
    (hy : node96924.low ≤ y ∧ y ≤ node96924.high)
    (l r A B k t : Rat) (hk : 0 ≤ k)
    (hl : 0 ≤ l) (hr : r ≤ 1) (ht : l ≤ t ∧ t ≤ r) :
    let s := search 48 (fun z => B-A+k*upperSlope node92933 node96924 z) l r
    A+(B-A)*t+k*penalty node92933 node96924 x y t ≤
      A+(B-A)*s+k*penalty node92933 node96924 x y s+k*(910116/10^25) := by
  exact contactRegret node92933 node96924 x y _ _ _ _ l r A B k t hx hy hk hl hr ht
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun z => envelope (node92933.weight / denom node92933 node96924) (node96924.weight / denom node92933 node96924)
      (width node92933 node96924) (-node92933.low) node96924.high (node92933.err^2) (node96924.err^2) z)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem near92933 (x y : Rat)
    (hx : node92933.low ≤ x ∧ x ≤ node92933.high)
    (hy : node96924.low ≤ y ∧ y ≤ node96924.high)
    (l r A B k t : Rat) (hk : 0 < k)
    (hl : 0 ≤ l) (hr : r ≤ 1) (ht : l ≤ t ∧ t ≤ r) :
    let s := search 48 (fun z => B-A+k*upperSlope node92933 node96924 z) l r
    let f := fun z => A+(B-A)*z+k*penalty node92933 node96924 x y z
    (∀ u, l ≤ u ∧ u ≤ r → f u ≤ f t+k/10^25) →
      s-319/10^12 < t ∧ t < s+319/10^12 := by
  intro s f near
  have hk0 := Rat.le_of_lt hk
  have hs := (optimized92933 x y hx hy l r A B k t hk0 hl hr ht).1
  refine nearRadius f l r t s k hk ht hs ?_ near
    (regret92933 x y hx hy l r A B k t hk0 hl hr ht)
  intro u hu
  have h := Rat.mul_le_mul_of_nonneg_left
    (midpoint node92933 node96924 x y t u hx.2 hy.1 (by grind) (by grind)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hk0
  unfold f
  grind

theorem sharpNear92933 (x y : Rat)
    (hx : node92933.low ≤ x ∧ x ≤ node92933.high)
    (hy : node96924.low ≤ y ∧ y ≤ node96924.high)
    (l r A B k t : Rat) (hk : 0 < k)
    (hl : 0 ≤ l) (hr : r ≤ 1) (ht : l ≤ t ∧ t ≤ r) :
    let s := search 48 (fun z => B-A+k*upperSlope node92933 node96924 z) l r
    let f := fun z => A+(B-A)*z+k*penalty node92933 node96924 x y z
    (∀ u, l ≤ u ∧ u ≤ r → f u ≤ f t+k/10^25) →
      (t-s)^2 ≤ (955/(3*10^12))^2 := by
  intro s f near
  have hk0 := Rat.le_of_lt hk
  have hs := (optimized92933 x y hx hy l r A B k t hk0 hl hr ht).1
  refine sharpRadius f l r t s k hk ht hs ?_ near
    (fun u hu => regret92933 x y hx hy l r A B k u hk0 hl hr hu)
  intro j hj
  have h := Rat.mul_le_mul_of_nonneg_left
    (weighted node92933 node96924 x y t s j hj hx.2 hy.1 (by grind) (by grind)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hk0
  unfold f
  grind

theorem blend92933 (x y : Rat)
    (hx : node92933.low ≤ x ∧ x ≤ node92933.high)
    (hy : node96924.low ≤ y ∧ y ≤ node96924.high)
    (l r a b k j t : Rat) (hk : 0 ≤ k) (hj : 0 ≤ j ∧ j ≤ 1)
    (hl : 0 ≤ l) (hr : r ≤ 1) (ht : l ≤ t ∧ t ≤ r) :
    let s := search 48 (fun z => a-0+k*upperSlope node92933 node96924 z) l r
    let u := search 48 (fun z => b-0+k*upperSlope node92933 node96924 z) l r
    let v := (1-j)*s+j*u
    let price := (1-j)*a+j*b
    l ≤ v ∧ v ≤ r ∧
      k*penalty node92933 node96924 x y t+price*t ≤ k*penalty node92933 node96924 x y v+price*v+
        k*(910116/10^25)+j*(1-j)*((b-a)*(u-s)-k*(9/10)*(u-s)^2) := by
  intro s u v price
  have hs : l ≤ s ∧ s ≤ r := (optimized92933 x y hx hy l r 0 a k t hk hl hr ht).1
  have hu : l ≤ u ∧ u ≤ r := (optimized92933 x y hx hy l r 0 b k t hk hl hr ht).1
  have h0 : 0 ≤ 1-j := by grind
  have hv : l ≤ v ∧ v ≤ r := by
    have := Rat.mul_le_mul_of_nonneg_left hs.1 h0
    have := Rat.mul_le_mul_of_nonneg_left hs.2 h0
    have := Rat.mul_le_mul_of_nonneg_left hu.1 hj.1
    have := Rat.mul_le_mul_of_nonneg_left hu.2 hj.1
    unfold v
    grind
  refine ⟨hv.1, hv.2, blendRegret (fun z => k*penalty node92933 node96924 x y z)
    a b s u t j (k*(9/10)) _ hj ?_ ?_ ?_⟩
  · have h := regret92933 x y hx hy l r 0 a k t hk hl hr ht
    unfold s
    grind
  · have h := regret92933 x y hx hy l r 0 b k t hk hl hr ht
    unfold u
    grind
  · have h := Rat.mul_le_mul_of_nonneg_left
      (weighted node92933 node96924 x y s u j hj hx.2 hy.1 (by grind) (by grind)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)) hk
    grind

theorem belowWinner92933 (x y : Rat)
    (hx : node92933.low ≤ x ∧ x ≤ node92933.high)
    (hy : node96924.low ≤ y ∧ y ≤ node96924.high)
    (t : Rat) (ht : 0 ≤ t) (hu : t ≤ 1) :
    penalty node92933 node96924 x y t < (9765247/39062500) := by
  have h := segment92933 x y hx hy t ht hu
  have gap : ((2452820919/10000000000) : Rat) < (9765247/39062500) := by decide +kernel
  grind

theorem quadratic96924 (x y : Rat)
    (hx : node96924.low ≤ x ∧ x ≤ node96924.high)
    (hy : node100914.low ≤ y ∧ y ≤ node100914.high)
    (t : Rat) (ht : 0 ≤ t) (hu : t ≤ 1) :
    penalty node96924 node100914 x y t + (9/10)*(t-(140813104976107/281474976710656))^2 ≤ (2497252533/10000000000) := by
  have h := majorize node96924 node100914 x y t hx hy ht hu (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  refine Rat.le_trans (Rat.add_le_add_right.mpr h) ?_
  unfold upper
  dsimp only
  rw [envelope]
  apply tangent _ _ _ _ (140813104976107/281474976710656) _ _ t ht hu <;> decide +kernel

theorem segment96924 (x y : Rat)
    (hx : node96924.low ≤ x ∧ x ≤ node96924.high)
    (hy : node100914.low ≤ y ∧ y ≤ node100914.high)
    (t : Rat) (ht : 0 ≤ t) (hu : t ≤ 1) :
    penalty node96924 node100914 x y t ≤ (2497252533/10000000000) := by
  have h := quadratic96924 x y hx hy t ht hu
  have sq := diffSq t (140813104976107/281474976710656)
  grind

theorem sample96924 (x y : Rat)
    (hx : node96924.low ≤ x ∧ x ≤ node96924.high)
    (hy : node100914.low ≤ y ∧ y ≤ node100914.high) :
    ∃ t : Rat, 0 ≤ t ∧ t ≤ 1 ∧ (2497252531/10000000000) ≤ penalty node96924 node100914 x y t := by
  refine ⟨(140813104976107/281474976710656), ?_, ?_, witness _ _ _ _ _ _ hx hy ?_ ?_ ?_ ?_ ?_⟩ <;> decide +kernel

theorem peak96924 (x y : Rat)
    (hx : node96924.low ≤ x ∧ x ≤ node96924.high)
    (hy : node100914.low ≤ y ∧ y ≤ node100914.high)
    (t : Rat) (ht : IsPeak (penalty node96924 node100914 x y) t) :
    ((140813104976107/281474976710656)-(3/200000) < t ∧ t < (140813104976107/281474976710656)+(3/200000)) ∧
    ∀ u, IsPeak (penalty node96924 node100914 x y) u → t = u := by
  constructor
  · obtain ⟨v, hv, hw, lower⟩ := sample96924 x y hx hy
    exact locate _ _ _ _ _ _ (quadratic96924 x y hx hy t ht.1.1 ht.1.2)
      (Rat.le_trans lower (ht.2 v hv hw)) (by decide +kernel) (by decide +kernel)
  · intro u hu
    refine uniquePeak _ ?_ t u ht hu
    intro a b ha hb
    exact midpoint _ _ _ _ _ _ hx.2 hy.1 ha hb
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem priced96924 (x y : Rat)
    (hx : node96924.low ≤ x ∧ x ≤ node96924.high)
    (hy : node100914.low ≤ y ∧ y ≤ node100914.high)
    (s l r A B k t : Rat) (hk : 0 ≤ k) (hs : 0 ≤ s ∧ s ≤ 1)
    (hl : 0 ≤ l) (hr : r ≤ 1) (hb : l ≤ t ∧ t ≤ r) :
    A+(B-A)*t+k*penalty node96924 node100914 x y t+k*(9/10)*(t-s)^2 ≤
      boxCap node96924 node100914 s l r A B k := by
  have ht := Rat.le_trans hl hb.1
  have hu := Rat.le_trans hb.2 hr
  have h := majorize node96924 node100914 x y t hx hy ht hu (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  unfold boxCap upperSlope upper
  unfold upper at h
  dsimp only at h ⊢
  rw [envelope] at h ⊢
  exact boxTangent _ _ _ _ _ _ _ _ _ _ _ _ h hk ⟨ht, hu⟩ hs hb (by decide +kernel)

theorem accuracy96924 (x y : Rat)
    (hx : node96924.low ≤ x ∧ x ≤ node96924.high)
    (hy : node100914.low ≤ y ∧ y ≤ node100914.high)
    (s l r A B k t : Rat) (hk : 0 ≤ k)
    (hl : 0 ≤ l) (hr : r ≤ 1) (hs : l ≤ s ∧ s ≤ r) (ht : l ≤ t ∧ t ≤ r)
    (hg : residual node96924 node100914 s l r A B k ≤ k*(1/2^47)) :
    A+(B-A)*t+k*penalty node96924 node100914 x y t+k*(9/10)*(t-s)^2 ≤
      A+(B-A)*s+k*penalty node96924 node100914 x y s+k*(143/10^12) := by
  have hu : 0 ≤ s ∧ s ≤ 1 := by grind
  have hv := verticalGap _ _ _ _ _ hx hy hu (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  exact Rat.le_trans (priced96924 x y hx hy s l r A B k t hk hu hl hr ht)
    (capWidth _ _ _ _ _ _ _ _ _ _ hk hv (by decide +kernel) hg)

theorem optimized96924 (x y : Rat)
    (hx : node96924.low ≤ x ∧ x ≤ node96924.high)
    (hy : node100914.low ≤ y ∧ y ≤ node100914.high)
    (l r A B k t : Rat) (hk : 0 ≤ k)
    (hl : 0 ≤ l) (hr : r ≤ 1) (ht : l ≤ t ∧ t ≤ r) :
    let s := search 48 (fun z => B-A+k*upperSlope node96924 node100914 z) l r
    (l ≤ s ∧ s ≤ r) ∧
      A+(B-A)*t+k*penalty node96924 node100914 x y t+k*(9/10)*(t-s)^2 ≤
      A+(B-A)*s+k*penalty node96924 node100914 x y s+k*(143/10^12) := by
  intro s
  have h : (l ≤ s ∧ s ≤ r) ∧ residual node96924 node100914 s l r A B k ≤ k*(1/2^47) := by
    unfold s residual upperSlope slope
    exact cubicSearch _ _ _ l r A B k hl hr (Rat.le_trans ht.1 ht.2) hk (by decide +kernel)
  exact ⟨h.1, accuracy96924 x y hx hy s l r A B k t hk hl hr h.1 ht h.2⟩

theorem sharp96924 (x y : Rat)
    (hx : node96924.low ≤ x ∧ x ≤ node96924.high)
    (hy : node100914.low ≤ y ∧ y ≤ node100914.high)
    (l r A B k t : Rat) (hk : 0 < k)
    (hl : 0 ≤ l) (hr : r ≤ 1) (ht : l ≤ t ∧ t ≤ r) :
    let s := search 48 (fun z => B-A+k*upperSlope node96924 node100914 z) l r
    A+(B-A)*s+k*penalty node96924 node100914 x y s ≤ A+(B-A)*t+k*penalty node96924 node100914 x y t →
      s-636/10^12 < t ∧ t < s+636/10^12 := by
  exact sharpContact node96924 node100914 x y _ _ _ _ l r A B k t hx hy hk hl hr ht
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun z => envelope (node96924.weight / denom node96924 node100914) (node100914.weight / denom node96924 node100914)
      (width node96924 node100914) (-node96924.low) node100914.high (node96924.err^2) (node100914.err^2) z)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem regret96924 (x y : Rat)
    (hx : node96924.low ≤ x ∧ x ≤ node96924.high)
    (hy : node100914.low ≤ y ∧ y ≤ node100914.high)
    (l r A B k t : Rat) (hk : 0 ≤ k)
    (hl : 0 ≤ l) (hr : r ≤ 1) (ht : l ≤ t ∧ t ≤ r) :
    let s := search 48 (fun z => B-A+k*upperSlope node96924 node100914 z) l r
    A+(B-A)*t+k*penalty node96924 node100914 x y t ≤
      A+(B-A)*s+k*penalty node96924 node100914 x y s+k*(910116/10^25) := by
  exact contactRegret node96924 node100914 x y _ _ _ _ l r A B k t hx hy hk hl hr ht
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun z => envelope (node96924.weight / denom node96924 node100914) (node100914.weight / denom node96924 node100914)
      (width node96924 node100914) (-node96924.low) node100914.high (node96924.err^2) (node100914.err^2) z)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem near96924 (x y : Rat)
    (hx : node96924.low ≤ x ∧ x ≤ node96924.high)
    (hy : node100914.low ≤ y ∧ y ≤ node100914.high)
    (l r A B k t : Rat) (hk : 0 < k)
    (hl : 0 ≤ l) (hr : r ≤ 1) (ht : l ≤ t ∧ t ≤ r) :
    let s := search 48 (fun z => B-A+k*upperSlope node96924 node100914 z) l r
    let f := fun z => A+(B-A)*z+k*penalty node96924 node100914 x y z
    (∀ u, l ≤ u ∧ u ≤ r → f u ≤ f t+k/10^25) →
      s-319/10^12 < t ∧ t < s+319/10^12 := by
  intro s f near
  have hk0 := Rat.le_of_lt hk
  have hs := (optimized96924 x y hx hy l r A B k t hk0 hl hr ht).1
  refine nearRadius f l r t s k hk ht hs ?_ near
    (regret96924 x y hx hy l r A B k t hk0 hl hr ht)
  intro u hu
  have h := Rat.mul_le_mul_of_nonneg_left
    (midpoint node96924 node100914 x y t u hx.2 hy.1 (by grind) (by grind)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hk0
  unfold f
  grind

theorem sharpNear96924 (x y : Rat)
    (hx : node96924.low ≤ x ∧ x ≤ node96924.high)
    (hy : node100914.low ≤ y ∧ y ≤ node100914.high)
    (l r A B k t : Rat) (hk : 0 < k)
    (hl : 0 ≤ l) (hr : r ≤ 1) (ht : l ≤ t ∧ t ≤ r) :
    let s := search 48 (fun z => B-A+k*upperSlope node96924 node100914 z) l r
    let f := fun z => A+(B-A)*z+k*penalty node96924 node100914 x y z
    (∀ u, l ≤ u ∧ u ≤ r → f u ≤ f t+k/10^25) →
      (t-s)^2 ≤ (955/(3*10^12))^2 := by
  intro s f near
  have hk0 := Rat.le_of_lt hk
  have hs := (optimized96924 x y hx hy l r A B k t hk0 hl hr ht).1
  refine sharpRadius f l r t s k hk ht hs ?_ near
    (fun u hu => regret96924 x y hx hy l r A B k u hk0 hl hr hu)
  intro j hj
  have h := Rat.mul_le_mul_of_nonneg_left
    (weighted node96924 node100914 x y t s j hj hx.2 hy.1 (by grind) (by grind)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hk0
  unfold f
  grind

theorem blend96924 (x y : Rat)
    (hx : node96924.low ≤ x ∧ x ≤ node96924.high)
    (hy : node100914.low ≤ y ∧ y ≤ node100914.high)
    (l r a b k j t : Rat) (hk : 0 ≤ k) (hj : 0 ≤ j ∧ j ≤ 1)
    (hl : 0 ≤ l) (hr : r ≤ 1) (ht : l ≤ t ∧ t ≤ r) :
    let s := search 48 (fun z => a-0+k*upperSlope node96924 node100914 z) l r
    let u := search 48 (fun z => b-0+k*upperSlope node96924 node100914 z) l r
    let v := (1-j)*s+j*u
    let price := (1-j)*a+j*b
    l ≤ v ∧ v ≤ r ∧
      k*penalty node96924 node100914 x y t+price*t ≤ k*penalty node96924 node100914 x y v+price*v+
        k*(910116/10^25)+j*(1-j)*((b-a)*(u-s)-k*(9/10)*(u-s)^2) := by
  intro s u v price
  have hs : l ≤ s ∧ s ≤ r := (optimized96924 x y hx hy l r 0 a k t hk hl hr ht).1
  have hu : l ≤ u ∧ u ≤ r := (optimized96924 x y hx hy l r 0 b k t hk hl hr ht).1
  have h0 : 0 ≤ 1-j := by grind
  have hv : l ≤ v ∧ v ≤ r := by
    have := Rat.mul_le_mul_of_nonneg_left hs.1 h0
    have := Rat.mul_le_mul_of_nonneg_left hs.2 h0
    have := Rat.mul_le_mul_of_nonneg_left hu.1 hj.1
    have := Rat.mul_le_mul_of_nonneg_left hu.2 hj.1
    unfold v
    grind
  refine ⟨hv.1, hv.2, blendRegret (fun z => k*penalty node96924 node100914 x y z)
    a b s u t j (k*(9/10)) _ hj ?_ ?_ ?_⟩
  · have h := regret96924 x y hx hy l r 0 a k t hk hl hr ht
    unfold s
    grind
  · have h := regret96924 x y hx hy l r 0 b k t hk hl hr ht
    unfold u
    grind
  · have h := Rat.mul_le_mul_of_nonneg_left
      (weighted node96924 node100914 x y s u j hj hx.2 hy.1 (by grind) (by grind)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)) hk
    grind

theorem belowWinner96924 (x y : Rat)
    (hx : node96924.low ≤ x ∧ x ≤ node96924.high)
    (hy : node100914.low ≤ y ∧ y ≤ node100914.high)
    (t : Rat) (ht : 0 ≤ t) (hu : t ≤ 1) :
    penalty node96924 node100914 x y t < (9765247/39062500) := by
  have h := segment96924 x y hx hy t ht hu
  have gap : ((2497252533/10000000000) : Rat) < (9765247/39062500) := by decide +kernel
  grind

theorem quadratic100914 (x y : Rat)
    (hx : node100914.low ≤ x ∧ x ≤ node100914.high)
    (hy : node104904.low ≤ y ∧ y ≤ node104904.high)
    (t : Rat) (ht : 0 ≤ t) (hu : t ≤ 1) :
    penalty node100914 node104904 x y t + (9/10)*(t-(141134266939605/281474976710656))^2 ≤ (2484895341/10000000000) := by
  have h := majorize node100914 node104904 x y t hx hy ht hu (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  refine Rat.le_trans (Rat.add_le_add_right.mpr h) ?_
  unfold upper
  dsimp only
  rw [envelope]
  apply tangent _ _ _ _ (141134266939605/281474976710656) _ _ t ht hu <;> decide +kernel

theorem segment100914 (x y : Rat)
    (hx : node100914.low ≤ x ∧ x ≤ node100914.high)
    (hy : node104904.low ≤ y ∧ y ≤ node104904.high)
    (t : Rat) (ht : 0 ≤ t) (hu : t ≤ 1) :
    penalty node100914 node104904 x y t ≤ (2484895341/10000000000) := by
  have h := quadratic100914 x y hx hy t ht hu
  have sq := diffSq t (141134266939605/281474976710656)
  grind

theorem sample100914 (x y : Rat)
    (hx : node100914.low ≤ x ∧ x ≤ node100914.high)
    (hy : node104904.low ≤ y ∧ y ≤ node104904.high) :
    ∃ t : Rat, 0 ≤ t ∧ t ≤ 1 ∧ (2484895339/10000000000) ≤ penalty node100914 node104904 x y t := by
  refine ⟨(141134266939605/281474976710656), ?_, ?_, witness _ _ _ _ _ _ hx hy ?_ ?_ ?_ ?_ ?_⟩ <;> decide +kernel

theorem peak100914 (x y : Rat)
    (hx : node100914.low ≤ x ∧ x ≤ node100914.high)
    (hy : node104904.low ≤ y ∧ y ≤ node104904.high)
    (t : Rat) (ht : IsPeak (penalty node100914 node104904 x y) t) :
    ((141134266939605/281474976710656)-(3/200000) < t ∧ t < (141134266939605/281474976710656)+(3/200000)) ∧
    ∀ u, IsPeak (penalty node100914 node104904 x y) u → t = u := by
  constructor
  · obtain ⟨v, hv, hw, lower⟩ := sample100914 x y hx hy
    exact locate _ _ _ _ _ _ (quadratic100914 x y hx hy t ht.1.1 ht.1.2)
      (Rat.le_trans lower (ht.2 v hv hw)) (by decide +kernel) (by decide +kernel)
  · intro u hu
    refine uniquePeak _ ?_ t u ht hu
    intro a b ha hb
    exact midpoint _ _ _ _ _ _ hx.2 hy.1 ha hb
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem priced100914 (x y : Rat)
    (hx : node100914.low ≤ x ∧ x ≤ node100914.high)
    (hy : node104904.low ≤ y ∧ y ≤ node104904.high)
    (s l r A B k t : Rat) (hk : 0 ≤ k) (hs : 0 ≤ s ∧ s ≤ 1)
    (hl : 0 ≤ l) (hr : r ≤ 1) (hb : l ≤ t ∧ t ≤ r) :
    A+(B-A)*t+k*penalty node100914 node104904 x y t+k*(9/10)*(t-s)^2 ≤
      boxCap node100914 node104904 s l r A B k := by
  have ht := Rat.le_trans hl hb.1
  have hu := Rat.le_trans hb.2 hr
  have h := majorize node100914 node104904 x y t hx hy ht hu (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  unfold boxCap upperSlope upper
  unfold upper at h
  dsimp only at h ⊢
  rw [envelope] at h ⊢
  exact boxTangent _ _ _ _ _ _ _ _ _ _ _ _ h hk ⟨ht, hu⟩ hs hb (by decide +kernel)

theorem accuracy100914 (x y : Rat)
    (hx : node100914.low ≤ x ∧ x ≤ node100914.high)
    (hy : node104904.low ≤ y ∧ y ≤ node104904.high)
    (s l r A B k t : Rat) (hk : 0 ≤ k)
    (hl : 0 ≤ l) (hr : r ≤ 1) (hs : l ≤ s ∧ s ≤ r) (ht : l ≤ t ∧ t ≤ r)
    (hg : residual node100914 node104904 s l r A B k ≤ k*(1/2^47)) :
    A+(B-A)*t+k*penalty node100914 node104904 x y t+k*(9/10)*(t-s)^2 ≤
      A+(B-A)*s+k*penalty node100914 node104904 x y s+k*(143/10^12) := by
  have hu : 0 ≤ s ∧ s ≤ 1 := by grind
  have hv := verticalGap _ _ _ _ _ hx hy hu (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  exact Rat.le_trans (priced100914 x y hx hy s l r A B k t hk hu hl hr ht)
    (capWidth _ _ _ _ _ _ _ _ _ _ hk hv (by decide +kernel) hg)

theorem optimized100914 (x y : Rat)
    (hx : node100914.low ≤ x ∧ x ≤ node100914.high)
    (hy : node104904.low ≤ y ∧ y ≤ node104904.high)
    (l r A B k t : Rat) (hk : 0 ≤ k)
    (hl : 0 ≤ l) (hr : r ≤ 1) (ht : l ≤ t ∧ t ≤ r) :
    let s := search 48 (fun z => B-A+k*upperSlope node100914 node104904 z) l r
    (l ≤ s ∧ s ≤ r) ∧
      A+(B-A)*t+k*penalty node100914 node104904 x y t+k*(9/10)*(t-s)^2 ≤
      A+(B-A)*s+k*penalty node100914 node104904 x y s+k*(143/10^12) := by
  intro s
  have h : (l ≤ s ∧ s ≤ r) ∧ residual node100914 node104904 s l r A B k ≤ k*(1/2^47) := by
    unfold s residual upperSlope slope
    exact cubicSearch _ _ _ l r A B k hl hr (Rat.le_trans ht.1 ht.2) hk (by decide +kernel)
  exact ⟨h.1, accuracy100914 x y hx hy s l r A B k t hk hl hr h.1 ht h.2⟩

theorem sharp100914 (x y : Rat)
    (hx : node100914.low ≤ x ∧ x ≤ node100914.high)
    (hy : node104904.low ≤ y ∧ y ≤ node104904.high)
    (l r A B k t : Rat) (hk : 0 < k)
    (hl : 0 ≤ l) (hr : r ≤ 1) (ht : l ≤ t ∧ t ≤ r) :
    let s := search 48 (fun z => B-A+k*upperSlope node100914 node104904 z) l r
    A+(B-A)*s+k*penalty node100914 node104904 x y s ≤ A+(B-A)*t+k*penalty node100914 node104904 x y t →
      s-636/10^12 < t ∧ t < s+636/10^12 := by
  exact sharpContact node100914 node104904 x y _ _ _ _ l r A B k t hx hy hk hl hr ht
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun z => envelope (node100914.weight / denom node100914 node104904) (node104904.weight / denom node100914 node104904)
      (width node100914 node104904) (-node100914.low) node104904.high (node100914.err^2) (node104904.err^2) z)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem regret100914 (x y : Rat)
    (hx : node100914.low ≤ x ∧ x ≤ node100914.high)
    (hy : node104904.low ≤ y ∧ y ≤ node104904.high)
    (l r A B k t : Rat) (hk : 0 ≤ k)
    (hl : 0 ≤ l) (hr : r ≤ 1) (ht : l ≤ t ∧ t ≤ r) :
    let s := search 48 (fun z => B-A+k*upperSlope node100914 node104904 z) l r
    A+(B-A)*t+k*penalty node100914 node104904 x y t ≤
      A+(B-A)*s+k*penalty node100914 node104904 x y s+k*(910116/10^25) := by
  exact contactRegret node100914 node104904 x y _ _ _ _ l r A B k t hx hy hk hl hr ht
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun z => envelope (node100914.weight / denom node100914 node104904) (node104904.weight / denom node100914 node104904)
      (width node100914 node104904) (-node100914.low) node104904.high (node100914.err^2) (node104904.err^2) z)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem near100914 (x y : Rat)
    (hx : node100914.low ≤ x ∧ x ≤ node100914.high)
    (hy : node104904.low ≤ y ∧ y ≤ node104904.high)
    (l r A B k t : Rat) (hk : 0 < k)
    (hl : 0 ≤ l) (hr : r ≤ 1) (ht : l ≤ t ∧ t ≤ r) :
    let s := search 48 (fun z => B-A+k*upperSlope node100914 node104904 z) l r
    let f := fun z => A+(B-A)*z+k*penalty node100914 node104904 x y z
    (∀ u, l ≤ u ∧ u ≤ r → f u ≤ f t+k/10^25) →
      s-319/10^12 < t ∧ t < s+319/10^12 := by
  intro s f near
  have hk0 := Rat.le_of_lt hk
  have hs := (optimized100914 x y hx hy l r A B k t hk0 hl hr ht).1
  refine nearRadius f l r t s k hk ht hs ?_ near
    (regret100914 x y hx hy l r A B k t hk0 hl hr ht)
  intro u hu
  have h := Rat.mul_le_mul_of_nonneg_left
    (midpoint node100914 node104904 x y t u hx.2 hy.1 (by grind) (by grind)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hk0
  unfold f
  grind

theorem sharpNear100914 (x y : Rat)
    (hx : node100914.low ≤ x ∧ x ≤ node100914.high)
    (hy : node104904.low ≤ y ∧ y ≤ node104904.high)
    (l r A B k t : Rat) (hk : 0 < k)
    (hl : 0 ≤ l) (hr : r ≤ 1) (ht : l ≤ t ∧ t ≤ r) :
    let s := search 48 (fun z => B-A+k*upperSlope node100914 node104904 z) l r
    let f := fun z => A+(B-A)*z+k*penalty node100914 node104904 x y z
    (∀ u, l ≤ u ∧ u ≤ r → f u ≤ f t+k/10^25) →
      (t-s)^2 ≤ (955/(3*10^12))^2 := by
  intro s f near
  have hk0 := Rat.le_of_lt hk
  have hs := (optimized100914 x y hx hy l r A B k t hk0 hl hr ht).1
  refine sharpRadius f l r t s k hk ht hs ?_ near
    (fun u hu => regret100914 x y hx hy l r A B k u hk0 hl hr hu)
  intro j hj
  have h := Rat.mul_le_mul_of_nonneg_left
    (weighted node100914 node104904 x y t s j hj hx.2 hy.1 (by grind) (by grind)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hk0
  unfold f
  grind

theorem blend100914 (x y : Rat)
    (hx : node100914.low ≤ x ∧ x ≤ node100914.high)
    (hy : node104904.low ≤ y ∧ y ≤ node104904.high)
    (l r a b k j t : Rat) (hk : 0 ≤ k) (hj : 0 ≤ j ∧ j ≤ 1)
    (hl : 0 ≤ l) (hr : r ≤ 1) (ht : l ≤ t ∧ t ≤ r) :
    let s := search 48 (fun z => a-0+k*upperSlope node100914 node104904 z) l r
    let u := search 48 (fun z => b-0+k*upperSlope node100914 node104904 z) l r
    let v := (1-j)*s+j*u
    let price := (1-j)*a+j*b
    l ≤ v ∧ v ≤ r ∧
      k*penalty node100914 node104904 x y t+price*t ≤ k*penalty node100914 node104904 x y v+price*v+
        k*(910116/10^25)+j*(1-j)*((b-a)*(u-s)-k*(9/10)*(u-s)^2) := by
  intro s u v price
  have hs : l ≤ s ∧ s ≤ r := (optimized100914 x y hx hy l r 0 a k t hk hl hr ht).1
  have hu : l ≤ u ∧ u ≤ r := (optimized100914 x y hx hy l r 0 b k t hk hl hr ht).1
  have h0 : 0 ≤ 1-j := by grind
  have hv : l ≤ v ∧ v ≤ r := by
    have := Rat.mul_le_mul_of_nonneg_left hs.1 h0
    have := Rat.mul_le_mul_of_nonneg_left hs.2 h0
    have := Rat.mul_le_mul_of_nonneg_left hu.1 hj.1
    have := Rat.mul_le_mul_of_nonneg_left hu.2 hj.1
    unfold v
    grind
  refine ⟨hv.1, hv.2, blendRegret (fun z => k*penalty node100914 node104904 x y z)
    a b s u t j (k*(9/10)) _ hj ?_ ?_ ?_⟩
  · have h := regret100914 x y hx hy l r 0 a k t hk hl hr ht
    unfold s
    grind
  · have h := regret100914 x y hx hy l r 0 b k t hk hl hr ht
    unfold u
    grind
  · have h := Rat.mul_le_mul_of_nonneg_left
      (weighted node100914 node104904 x y s u j hj hx.2 hy.1 (by grind) (by grind)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)) hk
    grind

theorem belowWinner100914 (x y : Rat)
    (hx : node100914.low ≤ x ∧ x ≤ node100914.high)
    (hy : node104904.low ≤ y ∧ y ≤ node104904.high)
    (t : Rat) (ht : 0 ≤ t) (hu : t ≤ 1) :
    penalty node100914 node104904 x y t < (9765247/39062500) := by
  have h := segment100914 x y hx hy t ht hu
  have gap : ((2484895341/10000000000) : Rat) < (9765247/39062500) := by decide +kernel
  grind

end BlochFresh
