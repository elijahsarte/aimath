# A direct Green self-test on the source disk

This is an informal proof. It uses the Stoilow hypotheses, the finite
forcing mass and a bounded correction near the pole. No transported test,
global Sobolev density theorem or change of area for K is required here.

## Statement

Let D be the open unit disk, G locally Lipschitz there, K a homeomorphism
of D onto D fixing zero, H nonconstant holomorphic on D and G=H∘K.
Assume the a.e. positive Jacobian and derivative chain from
FactorDerivativeData32. Use the existing symmetric Green tensor T of G
with determinant one and λ⁻¹I ≤ T ≤ λI a.e. for a finite λ≥1.
Let R(z)=−log|z|, u=R∘K−R on D minus zero. Suppose u is bounded
near zero, for example if K has a nonzero complex derivative there.
Assume

    W = ∫_D (tr T−2) |∇R|² < ∞.

Then the actual a.e. derivative of u satisfies

    E = ∫_D ∇u · T∇u = −∫_D ∇u · (T−I)∇R ≤ W.

Zero extension, radial absolute continuity and finite energy are not
premises. The global deformation and the bound on its forcing mass
are separate issues.

## A stream function on each small ball

Remove the locally finite set S consisting of zero and the preimages
under K of the zeros of H′. Local finiteness follows from analyticity,
nonconstancy and compactness of images of compact sets. On D minus S,
K is locally Lipschitz by the local inverse theorem for H and continuity
of K. Thus u is locally Lipschitz as well. On sufficiently small balls
in this open set take any smooth local angle branches at z and K(z).
Let J be positive quarter turn. Since ∇R=J∇arg and
T=(det B) B⁻¹ B⁻ᵀ for B=DK a.e. (the conformal factor H′ cancels),

    T Bᵀ J = (det B) B⁻¹ J = J Bᵀ,
    A := T∇u + (T−I)∇R = J∇(arg K − arg z).

The mixed distributional derivatives commute. Hence A is divergence
free locally and on all of D minus S. In particular ∫ A·∇φ=0 for
each compactly supported Lipschitz φ there. Indeed smooth such a test
by convolution in a compact neighborhood of its support. Its gradients
converge in L¹ there by translation continuity, while A is locally bounded.
The angle branches need not agree across different balls.

## Removing the boundary and exceptional points

The correction tends uniformly to zero at the boundary since the inverse
image by K of each closed subdisk of radius less than one is compact.
Thus u is bounded on the punctured disk. For ε>0 put

    v = sign(u) max(|u|−ε,0),   Ω = {|u|>ε}.

The closure of Ω is compact in D. Off S, ∇v=1_Ω∇u a.e., since a
locally Lipschitz function has zero differential a.e. on each fixed
level set by the density point theorem.

Around the finitely many exceptional points meeting a compact neighborhood
of the closure choose disjoint balls compactly contained in D, of fixed
radii b. In each such ball set ηₙ equal to zero for distance r≤b exp(−n),
to 1+log(r/b)/n for b exp(−n)<r<b, and to one outside. Thus 0≤ηₙ≤1,
ηₙ→1 off the exceptional points and the Dirichlet cost per ball is
2π/n by direct radial integration. The test ηₙ²v is Lipschitz with
compact support in D minus S, extended by zero on the deleted neighborhoods.
No bound on the energy near the exceptional points has been used.

Put f=(T−I)∇R. By the two-dimensional determinant-one identity,
f·T⁻¹f=(tr T−2)|∇R|². Write

    s² = ∫_Ω ηₙ² ∇u·T∇u,    w=√W,
    h = 2 ‖u‖∞ √λ ‖∇ηₙ‖₂.

All test integrals are finite. Expanding ∫ A·∇(ηₙ²v)=0 and applying
Cauchy–Schwarz to each term in the T and inverse T norms gives

    s² ≤ s w + h(s+w).

Indeed the cutoff error is 2∫_Ω ηₙ v (T∇u+f)·∇ηₙ. Both summands
retain a factor ηₙ, so bounding these costs h s and h w respectively.
If s>w then division by s yields s−w≤2h. Otherwise the same upper
bound s≤w+2h is immediate. Fatou as n→∞ therefore gives energy ≤W
on Ω. Taking ε↓0 and using zero derivative a.e. on the zero level
proves E≤W. The forcing pairing is now absolutely integrable by
Cauchy–Schwarz. In the original test equality the cutoff error tends
to zero since s is uniformly bounded. Dominated convergence in n and
then ε gives E=−∫∇u·f as claimed.

## Further consequences and scope

The zero extension of u has weak gradient equal to the zero extension
of the actual gradient. For fixed ε use the same compact Lipschitz
tests ηₙ²v as approximants. Their gradients converge in L² to 1_Ω∇u,
extended by zero, by dominated convergence and the vanishing cutoff
cost. Their values converge in L² to v. Sending ε to zero gives u and
its gradient in L². Convolving each compact approximant with a sufficiently
small smooth mollifier supported within its distance to the boundary
also proves membership in the zero-trace Sobolev space.

The exact finite regression in flux.py exercises the matrix identities
and scalar inequality only. Run python3 -B research-campaign/bloch/flux.py.
This does not establish the analytic proof in Lean or improve a numerical
upper endpoint by itself.

## Recovering the regular value

Assume in addition that K is holomorphic near zero with nonzero derivative.
Then u extends continuously there with value −log|K′(0)| and T=I there
a.e. In the notation above A belongs to L² by ellipticity and the energy
estimate. For a smooth compactly supported test in D, multiply it by
the same finite-point cutoffs on a neighborhood of its support. As
n tends to infinity the gradients converge in L². Thus A is divergence
free on all of D.

For 0<δ<1 use φδ=min(R,−log δ), with the capped value at zero. This
is a valid test by first replacing it by (φδ−ε)₊ and then smoothing
inside D. Its gradient is 1_{|z|>δ}∇R. For each fixed δ,

    ∫_D ∇u·∇φδ = ∫₀²π u(δ exp(iθ)) dθ.

For a smooth compactly supported u this follows by polar integration of
the radial derivative. To pass to our u use the compact approximants
above, choosing the exceptional-point cutoff balls so small that they
miss the circle of radius δ. This works for every δ sufficiently small
since K is holomorphic and regular near zero and H′ has isolated zeros.
For each ε the finitely many points can be treated separately. The
approximants then converge uniformly on that circle by choosing each
mollification sufficiently fine, while retaining L² gradient convergence.

Testing with φδ and letting δ decrease to zero now gives

    2πu(0) = −∫_D ∇R·(T−I)∇R − ∫_D f·∇u
            = −∫_D ∇R·(T−I)∇R + E.

There is no singular integral limit for the last two terms, because
T−I vanishes near the pole. Dividing by 2π recovers the regular-value
formula with normalized area measure dA/(2π).
