# From the angular tests to holomorphic right inverses

OpenAI Codex. This is a mathematical proof on paper for the final
geometric and analytic steps of lower_angular_complete.md. It gives
a quantitative fixed point construction without a winding argument.
The underlying angular and shifted estimates are inputs here.

## Constructing the center in the large-antipodal branch

Write p(u)=Re(f(Ru) conjugate(u)), |u|=1. Suppose that every balanced
weighted average on two or three rays is at least L. Balanced means
that the weighted sum of the rays vanishes, with nonnegative weights
summing to one. Maximize over complex c the function

    m(c) = min_{|u|=1} p(u) − Re(c conjugate(u)),

where the minimum is of the whole difference. This is 1-Lipschitz
and bounded above by max p − |c| by taking u along c. A maximizer
exists. Its compact set of minimizing rays cannot lie in an open
semicircle. Indeed, if Re(e conjugate(u))>0 there for some unit e,
the same holds on a neighborhood. Outside this neighborhood the
minimum has strict positive slack by compactness. Replacing c by
c−εe for sufficiently small ε>0 would strictly increase m.

An antipodal pair of minimizers gives m≥L by averaging. Otherwise
set one minimizing angle to zero and use angles in (−π,π), a compact
set of angles for these rays since the antipode is absent. The two
extreme angles have difference greater than π by the semicircle
condition and absence of antipodes. They and zero give three cyclic
gaps strictly below π. Weights proportional to the sines of the
opposite gaps balance the rays by the planar determinant identity.
Averaging on these minimizers again gives m≥L.

The shortest gap 2θ is at most 2π/3. Orient its midpoint to zero
and write the rays as exp(±iθ), −exp(iφ). The other gaps π−θ±φ
lie in [2θ,π), so |φ|≤min(θ,π−3θ). With t=tan(θ/2) and tv=tan(φ/2),
the triple angle formula gives (3−t²)t²|v|≤1−3t², including the
equilateral limit. For h(x)=(1−x²)/(1+x²) the third weight is
W=h(t)/(h(t)+h(tv)), and the first two are

    (1−W ± W v (1+t²)/(1+t²v²))/2.

These follow by solving the real and imaginary balance equations.
For the antipodal case one may take t=v=0. Rotate the function with
the coordinates and reflect by complex conjugation if needed to make
v≥0. These operations preserve the normalized envelope and the
all-directions antipodal inequality. This connects the argument to
the canonical tests of revision 20.

## A holomorphic iteration for both branches

Let F be holomorphic on a neighborhood of the closed unit disk and
suppose Re(F(u) conjugate(u))≥L>0 on its boundary. Write a=F(0),
A=|a|, and define

    H(z) = (F(z)−a)/z + conjugate(a) z

using the removable value at zero. The correction does not change
the boundary real part of F(u)/u, so Re H≥L by the minimum principle.
For |w|<L, freeze H at z and put

    Δ = H² + 4 conjugate(a) (a−w),
    X(z,w) = 2(w−a)/(H + sqrt(Δ)).

The principal square root works globally. Write H=s+it and choose
u+iv of modulus |w| with conjugate(a) w=A(u+iv). If Δ is real then
t=2Av/s and

    Δ = (s−2A u/s)² + 4A²(1−(u²+v²)/s²) > 0

since s≥L>|w|, with Δ=s² when A=0. The denominator has strictly
positive real part. Thus X is jointly holomorphic and solves

    −conjugate(a) X² + H X + a − w = 0.

Keeping H fixed, scale a,w together by τ from zero to one. The same
formula defines a continuous root starting at zero. On |X|=1 the
real part of the scaled polynomial times conjugate(X) would be
s−τ Re(w conjugate(X))>0. Hence ρ=|X|<1. For ρ>0 take real parts
after multiplying by conjugate(X)/ρ to obtain
Lρ≤|w|+A(1−ρ²), also true at zero. Thus on |w|≤r<L,

    ρ ≤ q = 1−(L−r)/(L+2A) < 1.

Take r positive. For fixed w, Schwarz–Pick applied to Y=X/q gives
a contraction in the disk metric |dz|/(1−|z|²). Indeed the derivative
norm is bounded by q(1−|Y|²)/(1−q²|Y|²)≤q, with the constant case
immediate. Integrate along paths and take the infimum. Starting
with Z₀(w)=0, iterate Zₙ₊₁(w)=X(Zₙ(w),w). The first step has metric
length at most atanh(q). By summing the geometric series the Euclidean
distance from Zₙ to every later iterate is at most

    qⁿ atanh(q)/(1−q).

The holomorphic iterates therefore converge locally uniformly on
|w|<L to a holomorphic Z with |Z(w)|≤q on the indicated closed subdisk.
At the fixed point the quadratic identity gives F(Z(w))=w, including
Z=0 by the removable definition. Moreover, Schwarz–Pick for Z on
the radius L disk and the chain rule give

    |F′(Z(w))| ≥ (L²−|w|²)/(L (1−|Z(w)|²)).

## Quantitative specialization and scope

Use F(z)=f(α+Rz)−c, R=.59, in the chosen coordinates. The envelope
implies |f(z)|≤atanh |z| by radial integration. In the centered case
α=0, evaluating the projection along c gives A=|c|≤atanh R−L.
In the shifted case α=(11/80)i, c=(.151−.05365573562691)i, so
A≤atanh(11/80)+|c|. For L=.448602291402, inverse_disk.py checks
L+2A<.921 in both cases using the first six terms of atanh and a
geometric upper bound on the rest. One may uniformly use
q=1−(L−r)/.921. The 5,976 rational checks of the discriminant identity
are regression tests. Its general proof is the displayed identity.

The function ζ ↦ α+R Z(ζ−c) is the required right inverse on the
target ball, with source modulus at most |α|+Rq<1. Undo rotations
or reflections on both source and target, and extend arbitrarily
outside the ball as in BlochFresh.Schlicht. For the original class,
apply guaranteed_of_blochNormalized to the resulting assertion for
all 0<r<L. The identity map supplies UpperWitness 1 by inclusion
of its target ball in the unit disk, so global_interval would give
L≤B. This implication still depends on all estimates yielding the
two boundary inequalities. No Lean endpoint has been established.
