# The first free derivative coefficient has favorable sign

**Correction.** The previous orientation of the second-face pole was
incorrect. See face_loss.md and orbit.md. Treat estimates depending
on that pole here as historical, including every translated packing
and signed cubic gain. The independent metric argument and inradius
iteration are unaffected. The corrected orbit bound supersedes all
these numerical endpoints.

Retain the geometric assumptions of harmonic.md and normalize
F(0)=0, F'(0)=1 with the first side normal on the positive real
axis. Assume the central mirror acts by conjugation in both frames.
Thus H=F' has real coefficients h_j supported on multiples of
three, h₀=1. Let q₀=C−√(C²−1) be the first side midpoint and
d=F(q₀) the flat inradius. Here .233<q₀<q=.234.

## Inradius iteration and coefficient sign

If d≤s, the mean of |H|² on the radius 1/2 disk is at most
M=4(5.2)s²/(3.14/4) by the same four-face argument.
Integrate the power series to q₀. Cauchy with squared coefficient
weights (1/2)^(2j)/(j+1) yields

    d ≤ q (1+sqrt((M−1)x/(4(1−x)))),    x=(2q)^6,

since the nonconstant degrees are 3,6,… and 1/(j+1)≤1/4.
Starting at s=.61, four rational upper updates give s<.244.
The first three crossing geometry of shells.md ensures the disk
of radius R=.59 meets at most 1+3+6 faces up to null edges. Thus
we can instead use M=10(5.2)s²/(3.14 R²)<2.82 on that disk.

The flat reflection relation on the real axis near q₀ is
F((Cx−1)/(x−C))=2d−F(x). Differentiating twice at q₀ gives

    H'(q₀)=λ H(q₀),    λ=1/(C−q₀)∈(.49,.5).

The j≥6 contribution to H'−λH has absolute value at most

    sqrt((M−1) 7·36 y²/(q²(1−4y))),    y=(q/R)^6.

Indeed apply Cauchy in the new area norm, bounding the absolute
derivative weight by j q^(j−1). The ratio of (j+1)j² at j+3 to
its value at j is at most four. This error is strictly less than
.49. The constant contribution is −λ, so h₃>0.

## Pairing with the two tests

Use harmonic.md with r=.233 and write z=1/ζ,
u=|ζ|². For the second side normal n we have n²+n+1=0 and

    z=((k−1)−(2+k)n)/(3C),
    A_j=−(1−u^(j+1)) z^(j+1).

Re(n A₀)<0. The constant test has additional cubic contribution
h₃ Re(n A₃) r⁶/4≤0 since Re(n z⁴)>0. The normalized first test
uses b=−u n z². Its cubic contribution is

    h₃ [Re(b n A₂) r⁵/4 + Re(conjugate(b) n A₄) r⁷/5].

Here Re(b n A₂)=u(1−u³) Re(n² z⁵), and Re(n² z⁵)>3 by exact
quadratic arithmetic. This compensates even the adverse bound
−h^(−5) on the second real part, where h=.69<|ζ|. These real-part
checks also hold for the conjugate side.

Thus in the moment numerators only degrees ≥6 of H need error
allowances. Use (M−1)(r/R)^12 for their mean square and the A
tails starting at 6,5,7 in place of 3,2,4. The denominators still
use the full degree ≥3 bound (M−1)(r/R)^6. The calculation in
reflection_gain.py gives saving >.007896 and conditional upper
.471861431215. This replaces the earlier second-face savings.
The reflection geometry and analytic implications remain informal.
