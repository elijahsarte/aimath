# Revision 47: second fixed radius and conformal support

The previous verified radius 0.588 cover is retained unchanged. This revision
certifies a separate complete angular cover at R=59/100. It does not use a
pointwise maximum across different source radii to obtain a common disk.

## Lower track

For the normalized derivative f'(z)=1+sum_{k>=2} a_k z^k, the balanced
projection on |z|=R is R+Re sum_{k>=2} a_k R^(k+1) nu_k/(k+1).
Every old sample constraint is independent of R. `radius_dual47.py` replaces
only the objective and the integrated infinite tail by their new-radius
values and replays rational nonnegative duals, fixed-point outward residuals
and the Parseval suffix bounds. Seven independently checked antipodal
certificates explore different radii; the new one at .590 yields
0.44855179648285565. This is not a proof of optimal radius selection.

The complete same-radius cover combines exact replays of old dual records,
1021 newly optimized records and the even/odd energy estimate of revision
46 evaluated at the new radius. For each Parseval radius rho the even
weighted squared sum S_even is bounded with a geometric remainder, while
S_odd uses exact squared angular moments through degree 59 and a geometric
remainder starting at degree 61. Writing A for the antipodal lower bound
and d=sqrt(C S_odd), if the even projection is >=A+d the total is >=A;
otherwise its distance below R is >=R-A-d when that is positive, and its
coefficient energy is >=(R-A-d)^2/S_even by Cauchy-Schwarz. The odd energy
then has the reduced budget C-(R-A-d)^2/S_even. Outward square roots and
five rational rho choices give the corner estimate. These are bounds for
one common function, not separately optimized directional functions.

The interpolation derivatives use the old reference projection enclosure
shifted from .588 by at most (R-.588)/(1-R^2), and an exact upper Riemann
sum for the radial integral of 1/(1-s^2). Thus |P-.55|<=.135. The first
and second angular derivative caps .84 and 3.45 follow from the constrained
Parseval method of revision 45 with the new objective and exact geometric
series remainders. The rotated-frame interval second derivatives and
edge-specific quadratic interpolation bound every cell at radius .590.

Sparse LP search initially left 31 cells below .448548. Extra local
cutting planes, one cell bisection and paired-weight redistribution
resolved those gaps. Solver output is untrusted; `replay_radius47.py`
reconstructs all 1913 corner bounds, verifies 2780 rational duals (including
seven antipodal comparisons), 1499 direct cells, 51 redundant cells, and
252 closed slabs. It verifies the merged 49-rectangle list in Lean.
The weakest replayed cell is approximately .4485489953489127. The exact
target is 4485489/10000000. The 144 old low-moment cells are now direct
cells. Discovery scripts use SciPy/NumPy and intermediate local pickles
(created and consumed only by the optional search scripts); replay does
not need them and must not load untrusted pickles. Discovery outputs do
not overwrite verified certificate files.

## Radius-independent center reduction

For continuous P(u)=Re(f(Ru) conjugate(u)), take the compact convex hull C
of (Re u, Im u, P(u)) on the unit circle. Its projection onto the first
two coordinates is the closed unit disk. Let m be the minimum third
coordinate of C above the origin. The point (0,0,m) is on the lower
boundary of the closed convex set C + {(0,0,s):s>=0}. A supporting
hyperplane has a strictly positive vertical component when oriented as
a lower support: the vertical ray forces nonnegativity, and a zero
vertical component contradicts the origin being interior to the planar
projection. Normalize to obtain P(u)>=m+c dot u. The minimizing point
lies in the supporting face of C; a convex representation uses only
points of the original curve in that face. Caratheodory in the support
plane (dimension <=2) gives at most three points, with nonnegative
weights summing to one and balanced first moment. The same balanced
triple parametrization as revision 18 applies without changing R.
Consequently a lower bound r for all such triples implies m>=r. The
support inequality gives the center; the already compiled winding
criterion applies on the radius-R disk. This is recorded as a scoped
external classical theorem, not an independently kernel-formalized
minimax proof. The canonical reparametrization itself is reused via
rescaling the argument, since its original theorem holds for arbitrary f.
No numerical or global lower bound is assumed by the center axiom.

## Upper track

The real-linear raw derivative E has zero antilinear part iff
E(1)+i E(i)=0, which implies E(i)=i E(1). For positive Jacobian this
makes the Green tensor the identity by the previously compiled conformal
identity. On the actual factor derivative data the raw Jacobian is
positive, by the composition with a nonzero complex derivative. Thus
actual forcing vanishes where the raw antilinear derivative vanishes.
A nonnegative integrable L agreeing with the squared reference gradient
where that derivative is nonzero controls the weighted reference energy
by 4k^2/(1-k^2) times integral L. The proof reuses revision 46. Exact
matrix checks exercise 27 deformation faces and 120 conformal matrices.
The actual support, localized L, area formula, weak gradient and Green
identities, boundary trace, density and global deformation remain open.
No new global upper endpoint or kernel-only lower proof is claimed.
