# Finite approximations to the strip deformation

OpenAI Codex. Informal theorem with the reflected geometry and
factorization hypotheses of reflected_bridge.md and flux.md.
The finite-support obstruction in vertex_variation.md forces some
radius increase in a compact approximation. This increase can be
made arbitrarily small with an explicit estimate.

Write F+V for any of the three deformations checked by shape_path.py.
Its flat derivative on each triangle is I+DV with ‖DV‖≤κ=.04.
For every s between zero and one, I+sDV has circumradius at most
one on that triangle. To see this for the specific candidates,
shape_path.py computes the squared-edge product P(s) and determinant
D(s) exactly in Q(√3). The Bernstein coefficients of D are positive
and those of (D²−P)/s are nonnegative for all 106 patterns of each
candidate. The Bernstein basis is nonnegative and sums to one, so
these comparisons cover the whole interval. There was no subdivision.

Let d(v) be graph distance from the three vertices of the central
face in the source triangulation. Let λ(d)=1 for d≤R and for d>R set

    λ(d)=max(0,1−ε sum_{k=R+1}^d 1/k),

where 0<ε≤.1. Replace each vertex displacement V(v) by
λ(d(v)) V(v) and interpolate affinely. The support is finite by local
finiteness and divergence of the harmonic series. Agreement at
shared edges follows from linear interpolation and the use of
the same scalar at each shared source vertex. The displacement
vanishes on the central face and equals the original on every
face with all its vertices at distance at most R.

The original unit-circumradius edge length is ℓ=√3. The bound on DV
and vanishing displacement at the central face imply |V(v)|≤κℓd(v)
along a shortest edge path. On a triangle choose one vertex v₀
at minimal distance d₀ and let λ₀=λ(d₀). Each other vertex differs
in distance by at most one and in multiplier by at most ε/(1+d₀).
Consequently the difference from the affine displacement λ₀V
is zero at v₀ and at most κℓε at its two other vertices. Their two
original edge vectors from v₀ form a matrix of least singular value
ℓ/√2. Thus the derivative differs from I+λ₀DV by at most
δ=2κε in operator norm.

The least singular value of I+λ₀DV is at least 1−κ. Put
η=δ/(1−κ)=ε/12. Each edge length increases by a factor at most
1+η over that affine reference, while the determinant decreases
by a factor at least (1−η)². The latter follows by factoring out
the reference matrix and bounding both singular values of the
remaining matrix from below. Therefore the circumradius is at most

    (1+η)³/(1−η)² ≤ 1+6η = 1+ε/2.

The inequality follows on the stated range from
η−14η²+5η³≥0. The cut-off derivatives remain within κ+δ of the
identity. Along the straight path from the original triangles
the determinant remains positive, and shared edges agree. The
winding-two argument of reflected_bridge.md applies unchanged.

Now send R to infinity and ε to zero. The truncated conductivity
tensors converge pointwise off the edges and vertices, are uniformly
elliptic and are the identity on the central face. Dominated
convergence gives convergence of the direct gain. For the correction
the pairing and the quadratic energy of each fixed Sobolev test
converge by dominated convergence and Cauchy–Schwarz. Taking the
supremum over tests proves the corresponding lower bound for the
limit inferior of the correction. With the circumradius bound
above, the inverse-disk comparison for the truncated maps approaches
the same conditional Bloch upper bound. This gives a finite
approximation argument. It does not give a practical number of faces
at the precision of the current strip computation.
