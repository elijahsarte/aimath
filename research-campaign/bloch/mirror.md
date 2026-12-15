# Antisymmetrizing a shear before the three rotations

This is a conditional, informal upper argument. It takes the centered
equilateral developing map and signed field of R13 as input. In particular
assume the following data.

* A locally finite reflected hyperbolic triangular tessellation of the
  disk as in shells.md and a holomorphic F taking each closed triangle
  homeomorphically to a flat equilateral triangle, with double branching
  at every vertex. Flat directions are those of three_shear15.py.
* The centered source rotation ω of angle 120 degrees acts by the same
  flat rotation about the image of zero. The mirror J(z)=λ conjugate(z),
  |λ|=1, fixes the centered triangle and acts by vertical reflection
  F(Jz)=2 Re F(0)−conjugate(F(z)).
* The R13 real primitive v for s, continuous and locally Lipschitz, with
  v=0 on the central triangle and affine expression s Im F plus a
  constant on each face. Here s=0 exactly on the central horizontal
  strip, invariant under J, and s=±1 elsewhere up to null edges.
  The first variation q(s) is at most −.000674 under R13's hypotheses.
  The usual AG normalization, Stoilow data and radius-cap transfer are
  also used.

## Mirror construction

Replace v by w=(v−v∘J)/2. Since Im F∘J=Im F, this is again an affine
primitive on every face with sign σ=(s−s∘J)/2. Mirror invariance of
the zero set ensures σ is still in {−1,0,1}. The signed shear jumps
obey the original edge compatibility by continuity.

The first variation does not change. In fact differentiation gives
F′(Jz)λ=−conjugate(F′(z)), so conjugate(F′)/(F′ z²) at Jz is the
complex conjugate of its value at z. Reflection preserves area, the
imaginary part changes sign, and q(s∘J)=−q(s). All these integrals
are absolutely convergent because s vanishes near zero. Thus q(σ)=q(s).

The triangle across the horizontal edge of the central triangle is
setwise fixed by J, since the edge is fixed setwise and its two incident
triangles are distinguished by the central triangle. Therefore σ=0
there. The other two adjacent triangles are joined to the central
triangle by nonhorizontal edges. Along each such edge, w is zero while
Im F varies, forcing their signs and constants to vanish as well.
Consequently all three rotated copies vanish on the central triangle
and its three neighbors. This is why the first cost starts at crossing
two. No invariance of a compact quotient under J is needed.

## Raw map and local branches

Form G=F+t Σ_{j=0}² ωʲ w(ω⁻ʲ z). The rotated terms are finite sums
of locally Lipschitz functions and agree across edges. In each flat
face G is affine with matrix I+tM in the R15 family, and the sum of
the three first variations is 3q(s) by the centered rotation identity.
Along the homotopy from zero to t every matrix remains orientation
preserving because its determinant is 1+τ² det M at parameter τ
and the endpoint determinants are positive. This also gives continuous
local inverses on individual closed triangles.

At each vertex consider all incident oriented flat edge vectors pointing
out of that vertex in source cyclic order. Adjacent pairs span strictly
positive angles less than π throughout the homotopy. Their positive
angle sum is continuous and a multiple of 2π because the incident
edge vectors agree across the shared edges. Initially it equals 4π
by double branching. Hence every direction away from the finitely
many edge rays is interior to two of the consecutive sectors, counted
cyclically. For each such pair of sectors sufficiently short image
rays lift to two distinct sector interiors converging to the same
vertex. This proves LocalBranching17 for G. Each point belongs to
a closed face, with its image triangle convex, its inverse branch
continuous, and its three vertices locally branching. The verified
circumradius bound gives the raw triangular condition of RawFaceCover31.

## Conditional comparison

After the first crossing all signs are zero. Apply the rank argument
of shells.md starting there. The cumulative costs are bounded at
successive crossings 2, 3, 4 by 1, 1.501 and 3.000002. Subsequent
crossings use the last bound as well. Each jth geodesic crossing uses
a reflection word of length j without consecutive equal labels, so the
same directional integration applies, now including all 24 words at
level four. At t=.000430, mirror.py checks the three layers on 8,192
rational bins each and every face matrix over Q(√3). The total energy
remainder coefficient is below 1.22783, and the shape coefficient is
at most 1.125001. With q≤−.002022 the logarithmic gain exceeds
.00000043442. The rational upper comparison gives **.471861448466**.

This changes the deformation and requires the centered source data
above. The energy comparison uses the informal flux.md argument.
Neither the geometric and first-variation inputs nor the entire analytic
bridge has been checked in Lean.
