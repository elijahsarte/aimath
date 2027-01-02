# Two further disks in each pulled-back second face

**Correction.** The previous orientation of the second-face pole was
incorrect. See face_loss.md and orbit.md. Treat estimates depending
on that pole here as historical, including every translated packing
and signed cubic gain. The independent metric argument and inradius
iteration are unaffected. The corrected orbit bound supersedes all
these numerical endpoints.

Use reflection_gain.md and retain the central test. In the same
w-plane add disks centered at v=−a p of radius b, where a=.32,
b=.086, and p is n or n². They are disjoint from one another and
the .233 disk. The squared distance from either center to the
nearest of the three geodesic circle centers is k−Ca+a²,
greater than (√(k−1)+b)². Thus each whole disk remains in
the central triangle before applying g.

Write E for area mean on one extra disk and R=.59. We have
Σ_{j≥3}|h_j|² R^(2j)/(j+1)≤1.82, summing multiples of three.
Set x=a/R, y=b/R. Then

    D₀ = Σ (j+1)x^(2j),
    D₁ = Σ (j+1) Σ_{i=1}^j binom(j,i)² x^(2j−2i) y^(2i)/(i+1).

Cauchy gives |H(v)−1|≤√(1.82 D₀) and
E |H−H(v)|²≤1.82 D₁. For the second estimate apply Cauchy to
w^j−v^j, then integrate the binomial expansion using orthogonality
on the translated disk. Both tails from j=36 are bounded by
Σ_{j≥36}(j+1)(x+y)^(2j), allowing all integers j. Since v³ is
real, H(v) is real, and the bounds ensure positivity. Normalize
J=H/H(v), obtaining E|J−1|²≤f² with f<.505 and E|J|²≤1+f².

Let u=|ζ|², d=1/(2C), c=Re(n conjugate(p)). From the explicit
formula for 1/ζ the two values of d_p=Re(p/ζ) are respectively
d and −(k+1)d. The squared distances to the poles ζ and
1/conjugate(ζ) are

    P=u+2au d_p+a²,    L=1/u+2a d_p+a².

Consequently Re(n A(v))=−(ud+ac)/P+(d+ac)/L. For a simple
reciprocal at squared distance P the mean squared deviation from
its center value is Σ_{i≥1} b^(2i)/((i+1)P^(i+1)), at most
b²/(2(P−b²)²). Triangle inequality for both poles gives

    ‖A−A(v)‖₂≤e=.708 b (1/(P−b²)+1/(L−b²)).

Using E J=1 and E A=A(v), the absolute value of the mean of
Re(n A conjugate(J)) is at least m−ef for m≤|Re(n A(v))|.
As in face_loss.md the normal loss on this disk is at least
(m−ef)²/(1+f²) in area average when m>ef. The normalization by
the positive real H(v) cancels. Each disk type again occurs six
times with factor 3b². These losses add to the central contribution
because the regions are disjoint.

python3 -B research-campaign/bloch/wings.py gives combined saving
>.0106859 and conditional upper .471861430932. This is an informal
refinement under the same assumptions, with exact scalar checks.
