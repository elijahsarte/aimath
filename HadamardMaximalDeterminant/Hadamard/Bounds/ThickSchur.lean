import Init

namespace Hadamard.ThickSchur

-- X and Z are the total body and foot weights.  The body coefficient
-- is a/b after minimizing each body at fixed total weight.
theorem local_square (a b x z : Int) :
    a * (a*x*x - 2*b*x*z) = (a*x-b*z)^2 - b*b*z*z := by
  grind

-- Y = a X - b Z.  H/p is the coefficient of (X+Z)^2.
-- The centered part k sum y_i^2 - Y^2 is handled separately.
theorem mean_square (a b p H k Y Z : Int) :
    (p*a+b*H*k) *
      (p*a*Y^2 + b*H*k*(Y+(a+b)*Z)^2 - p*a*a*b*k*Z^2) =
    ((p*a+b*H*k)*Y+b*H*k*(a+b)*Z)^2 -
      p*a*b*k*(a*(p*a+b*H*k)-H*(a+b)^2)*Z^2 := by
  grind

-- Exact increment of the scaled variance when appending x.
theorem variance_step (k s q x : Int) :
    k*((k+1)*(q+x^2)-(s+x)^2) =
      (k+1)*(k*q-s^2)+(k*x-s)^2 := by
  grind

theorem variance (xs : List Int) :
    xs.sum^2 ≤ (xs.length : Int) * (xs.map (fun x => x^2)).sum := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    cases xs with
    | nil => simp <;> grind
    | cons y ys =>
      let k : Int := (y::ys).length
      let s := (y::ys).sum
      let q := ((y::ys).map (fun x => x^2)).sum
      have hk : 0 < k := by simp [k]
      have h := Int.mul_nonneg (show 0 ≤ k+1 by omega)
        (show 0 ≤ k*q-s^2 from Int.sub_nonneg.mpr ih)
      have sq : 0 ≤ (k*x-s)^2 := by
        rcases Int.le_total 0 (k*x-s) with h0 | h0
        · have := Int.mul_nonneg h0 h0
          grind
        · have := Int.mul_nonpos_of_nonpos_of_nonneg h0 (show 0 ≤ -(k*x-s) by omega)
          grind
      have eq := variance_step k s q x
      change (x+s)^2 ≤ (↑((y::ys).length+1) : Int)*(x^2+q)
      rw [Int.natCast_add, Int.natCast_one]
      change (x+s)^2 ≤ (k+1)*(x^2+q)
      apply Classical.byContradiction
      intro bad
      have := Int.mul_neg_of_pos_of_neg hk (show (k+1)*(x^2+q)-(x+s)^2 < 0 by omega)
      grind

-- Common denominator for the response sum. A positive final margin
-- forces a positive previous margin
-- when the previous product is positive and the new pivot is positive.
def margin (L C d t : Int) := L*d-C*t

theorem prefix_pos (L C d t u f : Int) (hc : 0 < C) (hd : 0 < d)
    (hu : 0 < u) (hf : 0 < f)
    (h : 0 < margin L C (d*u) (t*u+d*f)) : 0 < margin L C d t := by
  have := Int.mul_pos hc (Int.mul_pos hd hf)
  unfold margin at *
  apply Classical.byContradiction
  intro bad
  have := Int.mul_nonpos_of_nonpos_of_nonneg (show L*d-C*t ≤ 0 by omega) (Int.le_of_lt hu)
  grind

-- Adding one foot to a scalar quadratic A*x^2 - C*(x+y)^2
-- with incoming effective coefficient C/V and local coefficient U/F.
theorem foot_square (U F C V x y : Int) :
    (U*V-C*F)*(U*V*x^2-C*F*(x+y)^2) =
    ((U*V-C*F)*x-C*F*y)^2 - U*V*C*F*y^2 := by
  grind

theorem next_margin (L C d t u f : Int) :
    margin L C (d*u) (t*u+d*f) = u*margin L C d t-C*d*f := by
  unfold margin
  grind

end Hadamard.ThickSchur
