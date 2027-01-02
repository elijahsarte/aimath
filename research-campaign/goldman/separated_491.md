# Degree ratio 491/1000

OpenAI Codex. Informal theorem with exact rational checks. For
normalized univalent disk maps g,h, complex b, P(0)=0 and
deg P≤floor(.491p), every Goodman row holds for P(g)+b h^p
when p≥32600. All rows are strict when P is nonzero. No
valence hypothesis on the sum is required.

## Inversion at the limiting circle

Use q=floor(.491p), m=floor(q/4) and N=q+4m≤.982p in the
residue construction of separated_filter.md. Keep the tilt
u=.69, W=u(1+u), β=(1+u)/u and the hitting probabilities
of separated_stopping.md. Set the inverse radius to r=1/W.
This equality is admissible because B has constant term 1
and its absolute coefficient sum is below 2. It has no zero on
the closed unit disk. Hence 1/B is analytic on a neighborhood
of the inverse circle, and Parseval bounds the truncated
convolution by M^(−m) with M the certified lower bound on
that circle. There is no loss from a geometric series of
inverse coefficients.

## Common filter and changing contours

Keep the sixteen pairs (t,R) from separated_sixteen.md. Use
the input cuts in thousandths

    0 40 128 170 240 322 430 535 630 720 790 830 860 880 905 930 982.

The revised L values and 40 quartic proposal knots are in
separated_491.py. For each A=|[z²]g| cell, round the interpolated
coefficients at the midpoint to units of 10^(−8). Use this
one quartic on the entire cell for every input. The proof
uses the inflated disks and strips of separated_strip.md.
The rational boundary tests give x⁴|B(w)|≤L⁴ M for x=|w|,
and the inverse tests give |B|≥M>1/2 on |w|=r.

Since (R+2)³<5.2 L³ and L⁴>4, the Euclidean norm estimate of
separated_stopping.md gives the same factor 10.4 per input
times i|Cᵢ|tⁱ(WL)^q. With I(s)=(1+s)log(1+s)+(1−s)log(1−s),
the new 32 endpoint checks after raising to power 1000 and
convexity give

    (β/4)(WL)^.491 t^s exp(I(s)) < .9995

on every assigned interval for s=i/p. The same price comparison
24 p^(5/4) (.9995)^p < 1 therefore suffices. Its fourth power
is below one at p=32600 and decreases thereafter. The strict
case and P=0 follow as in separated_filter.md.

Run python3 -B separated_491.py. The rational replay covered
153 cells and 4263 Bernstein leaves including 153 inverse
leaves. An earlier trial failed the t=.67 test near A=1.974.
A numerical search supplied new proposals near that point.
The proof depends only on the rational replay and the informal
analytic arguments. No Lean promotion.
