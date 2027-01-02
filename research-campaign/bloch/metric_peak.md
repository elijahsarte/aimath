# The hyperbolic derivative peaks at the central point

**Correction.** The previous orientation of the second-face pole was
incorrect. See face_loss.md and orbit.md. Treat estimates depending
on that pole here as historical, including every translated packing
and signed cubic gain. The independent metric argument and inradius
iteration are unaffected. The corrected orbit bound supersedes all
these numerical endpoints.

Here is an informal consequence of the reflected developing-map
hypotheses of mirror.md. Normalize F(0)=0 and F'(0)=1 in the
central flat coordinates. Assume a central equilateral image with
all its dihedral symmetries acting by source disk isometries, double
branch vertices, a regular conformal extension across the open edges,
and tessellation copies given by source hyperbolic reflections
intertwining the flat reflections. Then everywhere in the source disk

    (1−|z|²)|F'(z)| ≤ 1.

## A coupled maximum argument

On the central flat triangle let u be the logarithm of the density
induced from |dz|/(1−|z|²) by the local inverse of F. It is smooth
away from vertices, including up to each open edge, and

    Δu = 4 exp(2u).

Indeed the inverse derivative contributes a harmonic logarithm, and
the disk expression follows by differentiation. Work in the flat
sector with corners O=(0,0), P=(d,0), V=(d,√3 d), where d is the
inradius. On each of the three straight boundaries ∂νu=0 by the
reflection assumptions. The sloping side OV is a symmetry axis of
the central face. The vertical side PV uses the neighboring face.

Write p=u_x and q=u_y. Each solves Δv=8 exp(2u)v. On PV we have
p=0 and ∂νq=0, by tangential differentiation of the Neumann
condition. On OP we have q=0 and ∂νp=0. On OV we have q=√3 p and
∂ν(p+√3 q)=0. The latter identity again uses equality of mixed
derivatives and the constant normal to a straight edge.

Cut out a sufficiently small disk about V. On its remaining arc both
p and q are nonnegative, as proved below. Multiply the equations by
p₋=min(p,0), q₋=min(q,0) respectively and integrate by parts. These
Lipschitz tests have gradients equal almost everywhere to the original
gradients on the negative sets and zero elsewhere. The total boundary
term vanishes. This is immediate on PV, OP and the cut arc. On OV,
q₋=√3 p₋ so the two terms sum to p₋ ∂ν(p+√3 q)=0. Hence

    ∫ (|∇p₋|²+|∇q₋|²+8 exp(2u)(p₋²+q₋²)) = 0.

Thus p,q≥0. The cuts can shrink to zero. Every segment from O in
the sector has nonnegative coordinate increments, so u≥u(O)=0.
Dihedral symmetry and then reflection in tessellation sides propagate
this bound everywhere regular. At a branch point F' vanishes.

## The singular arc

Let r be flat distance to V. In a holomorphic source chart ζ near
the vertex, F=V+ζ² by simple branching. The pulled-back smooth
source density in this chart is positive. Hence
u=−(log r)/2+L with L a smooth function of a branch of √(w−V)
including a constant factor in the logarithm. Its first derivatives
are O(r^(−1/2)) and its second derivatives O(r^(−3/2)) by the
chain rule, uniformly up to the sector edges.

Write X=d−x and Y=√3 d−y. In the sector 0≤√3 X≤Y so
Y≥√3 r/2. This makes q=Y/(2r²)+O(r^(−1/2)) positive for small r.
For p use L_x(d,y)=0, since both the leading singularity and u are
even across PV. On the horizontal segment from x to d at this y,
the distance to V is at least Y. Thus |L_x(x,y)|=O(X r^(−3/2)).
Consequently p=X/(2r²)+O(X r^(−3/2))≥0 for small r uniformly,
including near PV. This proves the needed arc condition.

This lemma is conditional on the stated geometry, not on a numerical
Bloch bound. It gives a global Parseval budget for H=F' and avoids
counting high layers of the tessellation in coefficient estimates.

## A consequence for the reflected test disks

On |w|=R=.866 the lemma bounds |H| by 4. Parseval and H(0)=1
give Σ_{j≥3} |h_j|² R^(2j) ≤ 15. In the midpoint identity of
reflection_gain.md the squared tail error is therefore at most

    15 · 36 x² / (q² (1−4x)),   x=(q/R)^6, q=.234.

Here we use j² rather than (j+1)j² because the norm is on the
circle. This implies h₃≤3.45 using q₀>.233 and λ<.5.

For each translated disk of wings.md use the same D₀,D₁ sums
starting at j=6 with the outer factor (j+1) removed. For j≥36
both tails are bounded by z^36/(1−z), z=((a+b)/R)². The cubic
term is treated separately. In particular the new lower bound on
H(v) is 1−3.45 a³−√(15D₀). The mean-square deviation norm before
division by H(v) is at most √(15 D₁) plus 3.45 times the norm
of w³−v³ evaluated from the same finite binomial sum. Everything
else in the translated disk test remains unchanged. When d−a/2 is
negative its lower quotient uses the lower denominator bound.

Take four pairs (a,b)=(.32,.086), (.446,.039), (.511,.024) and
(.55,.012). The corresponding radial intervals are disjoint and
each pair satisfies the inclusion checks. Their 48 images can thus
be used together with the 6 central disks of reflection_gain.md.
python3 -B research-campaign/bloch/packing.py verifies the rational
tests and the combined saving >.028091. The resulting conditional
upper is .471861429162. This replaces the wings.py packing.
