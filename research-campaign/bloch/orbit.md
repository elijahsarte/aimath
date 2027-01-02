# A six-direction lower bound without derivative estimates

Assume the reflected development of face_loss.md with the centered
dihedral symmetry of metric_peak.md and all the analytic prerequisites
of the mirror comparison. The following informal argument replaces
the entire packing bound. It applies to the same six second faces,
so the two savings cannot be added.

## Eliminate the derivative angle

Write n=exp(2πi/3), k=(5+3√3)/2, C=√k. Use the coordinate W=Cw
on the central triangle. The two scaled poles Cζ and C/conjugate(ζ)
from face_loss.md have coordinates in the basis (1,i√3)

    P = (−3k², k(2+k))/(2(1+k+k²)),    Q = (−k/2,(k+2)/6).

Write P₊=P, P₋=conjugate(P) and similarly for Q. For j=0,1,2
and s=±1 form the six complex numbers

    Bⱼₛ = n^s (1/(n^j W−Pₛ) − 1/(n^j W−Qₛ)).

Let T be the six by two real matrix of their real and imaginary
parts. Integrate on the sector W=x+i√3 y with 0≤y≤x. The total
loss from the six second faces is at least

    (3/π) ∫ σ_min(T)² dArea(W)

over the portion of this sector inside the central triangle.
Indeed, for one second face, pull its normal loss back as in
face_loss.md. Scaling by C cancels between the squared logarithmic
derivative and the area. Split the central triangle into three
rotations and their three conjugates. H=F'/F'(0) is invariant under
rotation of the argument and respects conjugation. Thus the three
direct sectors use Bⱼ₊ with a common unit vector H/|H| in the real
plane. On the three reflected sectors conjugate the entire projection
and permute j to get Bⱼ₋ with the very same vector. The sum of the
six squared projections is at least the squared least singular value.
The other second faces give identical bounds by rotations and
reflection. The prefactor includes the 1/(2π) normalization.

## Integer bounds

orbit.py uses scale M=10⁸. Coordinates are in (1,i√3) throughout.
The grid spacing is 1/N, N=1000. Keep cells 0≤j<i<N, with right
endpoint X and lower endpoint Y in scaled units, only if

    X²+3Y² ≥ K(2X−M),

where K/M is the upper bound on k (for 2X≤M this passes trivially).
The central side normal 1 has largest projection in this sector,
and x²+3y²−2kx+k decreases in x up to x=1 and increases in y.
All retained cells therefore lie in the triangle. They are inside
the scaled source disk since x²+3y²≤4<k. Omitted cells can only
decrease the integral. The area of a cell is √3/N².

A grid center and its rotations are exact at scale M by divisibility.
The approximate scaled pole coordinates differ from their true values
by at most 2 each. Thus a reciprocal's argument changes from its
computed center by at most δ=M/N+4 scaled units throughout a cell.
If r is the rounded-down scaled distance at the center, its reciprocal
at output scale M changes by at most

    M²δ / (r(r−δ)).

Each integer division truncating the real and i√3 coordinates adds
Euclidean error at most 2 scaled units. Two reciprocals and the
final multiplication by the unit n^s use at most 6 such units in
total, covered by 8. Sum the squared row errors to bound the squared
Frobenius error of the entire matrix. Its square root bounds the
change of the least singular value by the triangle inequality.
For the computed matrix the squared singular values are exactly
the eigenvalues of the matrix with diagonal a,c and off-diagonal
√3 b in the code. Every upward integer square root uses one plus
the floor. The lower singular value estimate is clipped at zero
before squaring.

With √3>1.73205 and π<3.14160, the 161331 retained cells certify
a saving >.05128970. At unchanged t=.00046417 the resulting
conditional upper is .471861426804. Run python3 -B
research-campaign/bloch/orbit.py. Only the arithmetic certificate
was checked in Python. The analytic inputs and this derivation
are informal, with no new Lean claim.
