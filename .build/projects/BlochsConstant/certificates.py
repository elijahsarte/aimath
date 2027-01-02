"""Check the generated Lean suffix or replace it with --write."""
import argparse
from math import isqrt
from pathlib import Path
from fractions import Fraction as Q
from joint_distance import CURVATURE, GRID, signed, offsets, error


def literal(x):
    return f"({x.numerator}/{x.denominator})"


def bounds(i):
    """Round outward using the exact minimizing corner at the witness."""
    lower, upper, s = signed(i)
    (l, m), (r, n) = GRID[i:i+2]
    h = Q(r-l, 10**6)
    scale = max(m, n)*(h+max(error(i), error(i+1)))**2
    left = h*s-offsets(i)[1]
    right = h*(1-s)+offsets(i+1)[0]
    assert min(left, right) >= 0 and 0 <= s <= 1
    corner = (m*(1-s)*left**2+n*s*right**2)/scale
    assert lower <= corner <= upper
    unit = 10**10
    return Q(corner*unit // 1, unit), Q(-(-upper*unit // 1), unit), s


def certificates():
    yield "namespace BlochFresh"
    for i, (angle, weight) in enumerate(GRID):
        yield f"def node{angle} : Node := ⟨{angle}, {weight}, {77+4*i}⟩"
    rows = [bounds(i) for i in range(len(GRID)-1)]
    winner = max(range(len(rows)), key=lambda i: rows[i][0])
    floor = rows[winner][0]
    assert floor > max(row[1] for i, row in enumerate(rows) if i != winner)
    for i, (lo, hi, s) in enumerate(rows):
        angle = GRID[i][0]
        p, q = f"node{angle}", f"node{GRID[i+1][0]}"
        args = f"""(x y : Rat)
    (hx : {p}.low ≤ x ∧ x ≤ {p}.high)
    (hy : {q}.low ≤ y ∧ y ≤ {q}.high)"""
        # Strict outward radius in millionths of the local parameter.
        radius = Q(1 + isqrt((hi-lo)*10**12 // CURVATURE), 10**6)
        assert 0 < s-radius < s+radius < 1
        yield f"""
theorem quadratic{angle} {args}
    (t : Rat) (ht : 0 ≤ t) (hu : t ≤ 1) :
    penalty {p} {q} x y t + {literal(CURVATURE)}*(t-{literal(s)})^2 ≤ {literal(hi)} := by
  have h := majorize {p} {q} x y t hx hy ht hu (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  refine Rat.le_trans (Rat.add_le_add_right.mpr h) ?_
  unfold upper
  dsimp only
  rw [envelope]
  apply tangent _ _ _ _ {literal(s)} _ _ t ht hu <;> decide +kernel

theorem segment{angle} {args}
    (t : Rat) (ht : 0 ≤ t) (hu : t ≤ 1) :
    penalty {p} {q} x y t ≤ {literal(hi)} := by
  have h := quadratic{angle} x y hx hy t ht hu
  have sq := diffSq t {literal(s)}
  grind

theorem sample{angle} {args} :
    ∃ t : Rat, 0 ≤ t ∧ t ≤ 1 ∧ {literal(lo)} ≤ penalty {p} {q} x y t := by
  refine ⟨{literal(s)}, ?_, ?_, witness _ _ _ _ _ _ hx hy ?_ ?_ ?_ ?_ ?_⟩ <;> decide +kernel"""
        yield f"""
theorem peak{angle} {args}
    (t : Rat) (ht : IsPeak (penalty {p} {q} x y) t) :
    ({literal(s)}-{literal(radius)} < t ∧ t < {literal(s)}+{literal(radius)}) ∧
    ∀ u, IsPeak (penalty {p} {q} x y) u → t = u := by
  constructor
  · obtain ⟨v, hv, hw, lower⟩ := sample{angle} x y hx hy
    exact locate _ _ _ _ _ _ (quadratic{angle} x y hx hy t ht.1.1 ht.1.2)
      (Rat.le_trans lower (ht.2 v hv hw)) (by decide +kernel) (by decide +kernel)
  · intro u hu
    refine uniquePeak _ ?_ t u ht hu
    intro a b ha hb
    exact midpoint _ _ _ _ _ _ hx.2 hy.1 ha hb
      (by decide +kernel) (by decide +kernel) (by decide +kernel)"""
        yield f"""
theorem priced{angle} {args}
    (s l r A B k t : Rat) (hk : 0 ≤ k) (hs : 0 ≤ s ∧ s ≤ 1)
    (hl : 0 ≤ l) (hr : r ≤ 1) (hb : l ≤ t ∧ t ≤ r) :
    A+(B-A)*t+k*penalty {p} {q} x y t+k*(9/10)*(t-s)^2 ≤
      boxCap {p} {q} s l r A B k := by
  have ht := Rat.le_trans hl hb.1
  have hu := Rat.le_trans hb.2 hr
  have h := majorize {p} {q} x y t hx hy ht hu (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  unfold boxCap upperSlope upper
  unfold upper at h
  dsimp only at h ⊢
  rw [envelope] at h ⊢
  exact boxTangent _ _ _ _ _ _ _ _ _ _ _ _ h hk ⟨ht, hu⟩ hs hb (by decide +kernel)"""
        yield f"""
theorem accuracy{angle} {args}
    (s l r A B k t : Rat) (hk : 0 ≤ k)
    (hl : 0 ≤ l) (hr : r ≤ 1) (hs : l ≤ s ∧ s ≤ r) (ht : l ≤ t ∧ t ≤ r)
    (hg : residual {p} {q} s l r A B k ≤ k*(1/2^47)) :
    A+(B-A)*t+k*penalty {p} {q} x y t+k*(9/10)*(t-s)^2 ≤
      A+(B-A)*s+k*penalty {p} {q} x y s+k*(143/10^12) := by
  have hu : 0 ≤ s ∧ s ≤ 1 := by grind
  have hv := verticalGap _ _ _ _ _ hx hy hu (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  exact Rat.le_trans (priced{angle} x y hx hy s l r A B k t hk hu hl hr ht)
    (capWidth _ _ _ _ _ _ _ _ _ _ hk hv (by decide +kernel) hg)"""
        yield f"""
theorem optimized{angle} {args}
    (l r A B k t : Rat) (hk : 0 ≤ k)
    (hl : 0 ≤ l) (hr : r ≤ 1) (ht : l ≤ t ∧ t ≤ r) :
    let s := search 48 (fun z => B-A+k*upperSlope {p} {q} z) l r
    (l ≤ s ∧ s ≤ r) ∧
      A+(B-A)*t+k*penalty {p} {q} x y t+k*(9/10)*(t-s)^2 ≤
      A+(B-A)*s+k*penalty {p} {q} x y s+k*(143/10^12) := by
  intro s
  have h : (l ≤ s ∧ s ≤ r) ∧ residual {p} {q} s l r A B k ≤ k*(1/2^47) := by
    unfold s residual upperSlope slope
    exact cubicSearch _ _ _ l r A B k hl hr (Rat.le_trans ht.1 ht.2) hk (by decide +kernel)
  exact ⟨h.1, accuracy{angle} x y hx hy s l r A B k t hk hl hr h.1 ht h.2⟩"""
        yield f"""
theorem sharp{angle} {args}
    (l r A B k t : Rat) (hk : 0 < k)
    (hl : 0 ≤ l) (hr : r ≤ 1) (ht : l ≤ t ∧ t ≤ r) :
    let s := search 48 (fun z => B-A+k*upperSlope {p} {q} z) l r
    A+(B-A)*s+k*penalty {p} {q} x y s ≤ A+(B-A)*t+k*penalty {p} {q} x y t →
      s-636/10^12 < t ∧ t < s+636/10^12 := by
  exact sharpContact {p} {q} x y _ _ _ _ l r A B k t hx hy hk hl hr ht
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun z => envelope ({p}.weight / denom {p} {q}) ({q}.weight / denom {p} {q})
      (width {p} {q}) (-{p}.low) {q}.high ({p}.err^2) ({q}.err^2) z)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)"""
        yield f"""
theorem regret{angle} {args}
    (l r A B k t : Rat) (hk : 0 ≤ k)
    (hl : 0 ≤ l) (hr : r ≤ 1) (ht : l ≤ t ∧ t ≤ r) :
    let s := search 48 (fun z => B-A+k*upperSlope {p} {q} z) l r
    A+(B-A)*t+k*penalty {p} {q} x y t ≤
      A+(B-A)*s+k*penalty {p} {q} x y s+k*(910116/10^25) := by
  exact contactRegret {p} {q} x y _ _ _ _ l r A B k t hx hy hk hl hr ht
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (fun z => envelope ({p}.weight / denom {p} {q}) ({q}.weight / denom {p} {q})
      (width {p} {q}) (-{p}.low) {q}.high ({p}.err^2) ({q}.err^2) z)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)"""
        yield f"""
theorem near{angle} {args}
    (l r A B k t : Rat) (hk : 0 < k)
    (hl : 0 ≤ l) (hr : r ≤ 1) (ht : l ≤ t ∧ t ≤ r) :
    let s := search 48 (fun z => B-A+k*upperSlope {p} {q} z) l r
    let f := fun z => A+(B-A)*z+k*penalty {p} {q} x y z
    (∀ u, l ≤ u ∧ u ≤ r → f u ≤ f t+k/10^25) →
      s-319/10^12 < t ∧ t < s+319/10^12 := by
  intro s f near
  have hk0 := Rat.le_of_lt hk
  have hs := (optimized{angle} x y hx hy l r A B k t hk0 hl hr ht).1
  refine nearRadius f l r t s k hk ht hs ?_ near
    (regret{angle} x y hx hy l r A B k t hk0 hl hr ht)
  intro u hu
  have h := Rat.mul_le_mul_of_nonneg_left
    (midpoint {p} {q} x y t u hx.2 hy.1 (by grind) (by grind)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hk0
  unfold f
  grind"""
        yield f"""
theorem sharpNear{angle} {args}
    (l r A B k t : Rat) (hk : 0 < k)
    (hl : 0 ≤ l) (hr : r ≤ 1) (ht : l ≤ t ∧ t ≤ r) :
    let s := search 48 (fun z => B-A+k*upperSlope {p} {q} z) l r
    let f := fun z => A+(B-A)*z+k*penalty {p} {q} x y z
    (∀ u, l ≤ u ∧ u ≤ r → f u ≤ f t+k/10^25) →
      (t-s)^2 ≤ (955/(3*10^12))^2 := by
  intro s f near
  have hk0 := Rat.le_of_lt hk
  have hs := (optimized{angle} x y hx hy l r A B k t hk0 hl hr ht).1
  refine sharpRadius f l r t s k hk ht hs ?_ near
    (fun u hu => regret{angle} x y hx hy l r A B k u hk0 hl hr hu)
  intro j hj
  have h := Rat.mul_le_mul_of_nonneg_left
    (weighted {p} {q} x y t s j hj hx.2 hy.1 (by grind) (by grind)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)) hk0
  unfold f
  grind"""
        yield f"""
theorem blend{angle} {args}
    (l r a b k j t : Rat) (hk : 0 ≤ k) (hj : 0 ≤ j ∧ j ≤ 1)
    (hl : 0 ≤ l) (hr : r ≤ 1) (ht : l ≤ t ∧ t ≤ r) :
    let s := search 48 (fun z => a-0+k*upperSlope {p} {q} z) l r
    let u := search 48 (fun z => b-0+k*upperSlope {p} {q} z) l r
    let v := (1-j)*s+j*u
    let price := (1-j)*a+j*b
    l ≤ v ∧ v ≤ r ∧
      k*penalty {p} {q} x y t+price*t ≤ k*penalty {p} {q} x y v+price*v+
        k*(910116/10^25)+j*(1-j)*((b-a)*(u-s)-k*(9/10)*(u-s)^2) := by
  intro s u v price
  have hs : l ≤ s ∧ s ≤ r := (optimized{angle} x y hx hy l r 0 a k t hk hl hr ht).1
  have hu : l ≤ u ∧ u ≤ r := (optimized{angle} x y hx hy l r 0 b k t hk hl hr ht).1
  have h0 : 0 ≤ 1-j := by grind
  have hv : l ≤ v ∧ v ≤ r := by
    have := Rat.mul_le_mul_of_nonneg_left hs.1 h0
    have := Rat.mul_le_mul_of_nonneg_left hs.2 h0
    have := Rat.mul_le_mul_of_nonneg_left hu.1 hj.1
    have := Rat.mul_le_mul_of_nonneg_left hu.2 hj.1
    unfold v
    grind
  refine ⟨hv.1, hv.2, blendRegret (fun z => k*penalty {p} {q} x y z)
    a b s u t j (k*(9/10)) _ hj ?_ ?_ ?_⟩
  · have h := regret{angle} x y hx hy l r 0 a k t hk hl hr ht
    unfold s
    grind
  · have h := regret{angle} x y hx hy l r 0 b k t hk hl hr ht
    unfold u
    grind
  · have h := Rat.mul_le_mul_of_nonneg_left
      (weighted {p} {q} x y s u j hj hx.2 hy.1 (by grind) (by grind)
        (by decide +kernel) (by decide +kernel) (by decide +kernel)) hk
    grind"""
        if i != winner:
            yield f"""
theorem belowWinner{angle} {args}
    (t : Rat) (ht : 0 ≤ t) (hu : t ≤ 1) :
    penalty {p} {q} x y t < {literal(floor)} := by
  have h := segment{angle} x y hx hy t ht hu
  have gap : ({literal(hi)} : Rat) < {literal(floor)} := by decide +kernel
  grind"""
    yield "\nend BlochFresh"

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    here = Path(__file__).resolve()
    path = here.with_name("Cubic.lean")
    if not path.is_file():
        for base in here.parents:
            candidate = base / "BlochsConstant" / "Cubic.lean"
            if candidate.is_file():
                path = candidate
                break
    source = path.read_text(encoding="utf8")
    marker = "-- Generated by certificates.py\n"
    prefix, _, _ = source.partition(marker)
    expected = prefix + marker + "\n".join(certificates()) + "\n"
    if args.write:
        path.write_text(expected, encoding="utf8", newline="\n")
    elif expected != source:
        raise SystemExit("Stale certificates. Run certificates.py --write")
