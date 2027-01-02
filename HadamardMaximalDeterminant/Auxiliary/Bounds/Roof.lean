import Init

namespace Hadamard.Roof

-- Eliminate the two outer modules. The inner off-diagonal multipliers
-- become ab/p for either choice of the outer edge.
theorem square (a b c d x y z u l : Int) (edge : l = 0 ∨ l = 1) :
    let p := a*b-l*x*y
    let q := c*p-z*x*b
    let r := d*p-u*y*a
    let s := c*d*p-d*z*x*b-c*u*y*a-z*u*(a*b-(1-l)*x*y)
    q*r-z*u*(a*b)^2 = p*s := by
  rcases edge with h|h <;> subst l <;> grind

def top (a b q r z u : Int) := z*r+u*q-2*z*u*a*b

-- Last column of the adjugate, with one extra factor p to clear
-- the outer solve. No positivity assumption on the roof pivot.
theorem solve (a b c d e x y z u v l p q r s : Int)
    (edge : l = 0 ∨ l = 1) (hp : p = a*b-l*x*y)
    (hq : q = c*p-z*x*b) (hr : r = d*p-u*y*a)
    (hs : q*r-z*u*(a*b)^2 = p*s) :
    let i := z*(u*a*b-r)
    let j := u*(z*a*b-q)
    let m := x*(l*y*j-b*i)
    let n := y*(l*x*i-a*j)
    a*m+x*(l*n+p*i) = 0 ∧ b*n+y*(l*m+p*j) = 0 ∧
    c*p*i+z*(m+p*j+p*s) = 0 ∧ d*p*j+u*(n+p*i+p*s) = 0 ∧
    e*p*s+v*(p*i+p*j) = p*(e*s-v*top a b q r z u) := by
  dsimp only [top]
  rw [← hs]
  clear hs
  subst q r p
  rcases edge with h|h <;> subst l <;> grind

-- Three singletons, a clique of order i at the second outer vertex
-- and a clique of order j at the roof. Divide out 5^(i+j-2).
def houseScore (i j : Int) :=
  let p := 6*(5+i)-i
  let q := 6*p-(5+i)
  let r := 6*p-i*6
  let s := 36*p-6*(5+i)-36*i-6*(5+i)
  let h := (5+j)*s-j*top 6 (5+i) q r 1 1
  let f := 25-i
  let g := 5*f-j*i*5
  3*h+5*(5*g-j*f)-g

theorem expansion (i j : Int) :
    houseScore i j = 18300+1860*i+2050*j+158*i*j := by
  unfold houseScore top
  grind

theorem maximum23 (i j : Int) (size : i+j = 20) :
    5^18 * houseScore i j ≤ 279357910156250000 ∧
    (5^18 * houseScore i j = 279357910156250000 ↔ i = 9) := by
  have gap : 73232 - houseScore i j =
      32*(i-9)^2 + 126*((i-9)*(i-10)) := by
    rw [expansion, show j = 20-i by omega]
    grind
  by_cases h : i = 9
  · subst i
    have hj : j = 11 := by omega
    subst j
    decide
  have pos : 0 < (i-9)^2 := by
    rw [show (i-9)^2 = (i-9)*(i-9) by grind]
    by_cases hi : i > 9
    · exact Int.mul_pos (by omega) (by omega)
    · exact Int.mul_pos_of_neg_of_neg (by omega) (by omega)
  have prod : 0 ≤ (i-9)*(i-10) := by
    by_cases hi : i > 9
    · exact Int.mul_nonneg (by omega) (by omega)
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  omega

end Hadamard.Roof
