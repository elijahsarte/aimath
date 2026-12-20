# A compression of the exterior area inequality

OpenAI Codex. Informal theorem with exact finite checks. If g,h
are normalized univalent disk maps, b is complex, P(0)=0,
deg P≤floor(.494p) and p≥31000, all Goodman rows hold for
P(g)+b h^p. All are strict when P is nonzero. No assumption
on the valence of the sum is needed.

## Controlling the real parts of two exterior coefficients

Keep F and D=F(Z) from separated_strip.md. For the radial
estimate only, rotate both planes so that D=q is positive
real. The first Laurent terms of F remain Z+b₁/Z+b₂/Z²+…
with the rotated coefficients. Write b₁=x+iv, y=Re b₂ and
z=Re b₃. The area estimate gives

    x²+v²+2y²+3z² ≤ 1.

There is another useful constraint. For real l, take the first
two negative coefficients of F+(l/2)(F²−2b₁). They are

    c₁=b₁+l b₂,      c₂=b₂+(l/2)(b₁²+2b₃).

By the joint area estimate of separated_strip.md,
|c₁|²+2|c₂|²≤1+l²/2. Thus |c₁+l c₂|≤1+l²/2 by Cauchy.
Taking the real part gives

    x+2l y+(l²/2)(x²−v²+2z) ≤ 1+l²/2.

Multiply this by k≥0 and the area estimate by ρ>kl²/2.
Completing squares in x,y,z and dropping the negative term
in v² gives, for arbitrary real A,B,

    A x + B y ≤ k(1+l²/2)+ρ+(A−k)²/(4ρ+2kl²)
                 +(B−2kl)²/(8ρ)+k²l⁴/(12ρ) = C.

## Improved radial tests

Write u=1/t. For q≥R>u, take the real parts of the two
higher errors in separated_sixteen.md. For m≥0,

    |D²−2b₁−Z²| + m |D³−3b₁D−3b₂−Z³|
       ≥ q²−u² + m(q³−u³) − (2+3mq)x − 3my.

The right side increases in q since x≤1. At q=R take
A=2+3mR and B=3m. Thus a positive lower bound
E=R²−u²+m(R³−u³)−C with

    (R−u)²+E²/(2+3m²)>−log(1−t²)

excludes q≥R. Rational triples (k,l,ρ) in separated_494.py
give R=2.04252 at t=.88, 2.06155 at t=.80, 2.16599 at t=.67
and 2.11413 at t=.72. Elsewhere retain the earlier radius
tests. Rotations in this radial argument impose no restrictions
on the orientation used for the strip estimate.

## Combining the estimates

Use the strip of separated_493.md with d=1.5 below t=.75,
1.25 on [.75,.85) and 1 above. Use q₀=floor(.494p),
filter exponent floor(q₀/4), and cutoff at most .988p.
The script gives three complete input tables. For a cell with
second-coefficient midpoint in [1.43,1.55), move the four
cuts .035,.090,.133,.818 to .026,.093,.129,.821 and use the
corresponding new prices. At midpoint at least 1.68 use the
ordinary cuts and t=.72 on the fourth interval. Elsewhere
use the ordinary cuts and t=.67 there. A common quartic
across the eighteen intervals in each cell suffices. The
geometric bound (R+2)³<5.5 L³ preserves the sufficient price
12 p^(5/4) (.9995)^p<1. The inversion and strictness arguments
of separated_491.md and separated_492.md apply.

Run python3 -B separated_494.py. The exact replay passed
80 hitting identities, all 108 endpoint comparisons across
the three tables, and 5525 Bernstein leaves over 167 cells.
Extra proposals between 1.95 and 2 fixed a failure on t=.56.
Numerical proposals alone are insufficient. The analytic
argument remains informal. No new Lean theorem.
