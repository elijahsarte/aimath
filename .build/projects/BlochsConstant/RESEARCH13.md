# Revision 13 — Signed shear and puncture geometry

## A new upper-bound construction (external analytic proof, Lean scalar deductions)

Target: B <= 0.471861627206, rather than the previous paper-derived 0.471861651863. This is a new deformation, not a reoptimization of the old parameter. The quantitative comparison uses Zhang, arXiv:2610.16808v1 (https://arxiv.org/html/2610.16808v1), particularly §§3, 4, 6, 8. The analytic construction below is an external bridge, explicitly registered in Lean. It has not been independently kernel-formalized, and the new Lean module is pending a local build. The published numerical enclosure for q_C is taken as given. No new numerical integral is used in this bound.

### Construction

Use exactly the developing map F, the marked double torus X, the first horizontal cylinder C, the base point w_* and the universal covering pi from §8.1. Put chi = indicator(pi^-1(C)). Let U be the component of pi^-1(C) containing 0, and chi_U its indicator. The centered triangular face is contained in U, so |z|<=1/5 is contained in U (Proposition 8.2 proof). Away from face edges, chi_U <= chi. The union of the two horizontal cylinder families covers the faces up to measure zero.

Let u_C be the real primitive of chi d Im F furnished by §8.1, normalized to vanish at 0. Let u_U be the single-strip primitive of chi_U d Im F from Proposition 4.1 and Lemma 4.2, also adjusted to vanish at 0. The latter is obtained by using Im F in U, constants equal to its boundary heights on the two complementary components, and a common additive constant. Let

    v = 2 u_C - (Im F - Im F(0)) - u_U,
    G_t = F + t v,
    s = 2 chi - 1 - chi_U.

Then dv=s d Im F a.e.; s=0 in U, +1 in all other first-cylinder lifts, -1 in second-cylinder lifts. All primitives are continuous and locally Lipschitz. The opposite shears match on shared horizontal edges since they differ only in horizontal displacements constant on each such edge; the global primitive ensures there is no inconsistency in these translations. On each triangular face G_t equals A_{ts} F plus a translation, where A_a(x,y)=(x+ay,y). Near 0, v=0. The same derivative/Jacobian calculation as Lemma 4.2 gives G_t a nonconstant quasiregular map, with J_G=|F'|² and |mu|<=|t|/sqrt(4+t²)<1. In particular no smoothness across an edge is required. Solve its Beltrami equation on D by a quasiconformal self-homeomorphism K_t fixing 0 and set H_t=G_t∘K_t^-1. This is holomorphic by Stoilow factorization. The local degrees at all vertices remain two: on each sector adjacent to a vertex the real affine shear is orientation preserving, and the resulting consecutive rays retain their cyclic order (horizontal rays fixed; a sheared nonhorizontal ray stays in the same open half-plane). Equivalently homotope t to 0 on a sufficiently small circle about the vertex, whose image relative to the vertex is never zero on any incident face. Thus the local winding degree is unchanged. The face inverse argument of §6 applies to all sheets, because each closed face maps homeomorphically onto a convex triangle, with critical vertices. The maximum circumradius of the undeformed and +/-t sheared equilateral faces is R(t)= (1/sqrt(3))*sqrt(1+3t²/4+9t⁴/16). Normalize at 0 using c_t=|H_t'(0)|>0. The normalized map f_t has cap at most R(t)/c_t. With c_0=1/(sqrt(3) A_AG), its log cap relative to A_AG is at most log(c_0/c_t)+1/2 log(1+3t²/4+9t⁴/16).

### First variation: cancellation and doubling

For real bounded coefficient a, denote the linear functional

    q(a) = (1/(2 pi)) Im pv ∫_D a(z) conjugate(F'(z))/(F'(z) z²) dA(z).

Use the same centered circular cutoff as (8.4). Zhang Lemma 8.3 gives q(chi)<-337/10^6. Zhang §8.3 shows q(1)=0 by threefold symmetry (also follows by substituting z→exp(2pi i/3) z on each centered annulus). We claim q(chi_U)=0 exactly. The centered equilateral triangle admits reflection J(z)=lambda conjugate(z), |lambda|=1, corresponding to the vertical reflection through the center of its flat image. By the Schwarz reflection construction / identity theorem, the identity F(Jz)=2 Re(w_*)-conjugate(F(z)) extends from the centered triangle to D. The strip U is invariant under J: it is the component containing 0 of the preimage of the horizontal open band, whose boundary lines are the levels Im F=0,h (Proposition 4.1). The reflected band is the same band and J fixes 0. Differentiating the reflection identity gives F'(Jz) lambda = -conjugate(F'(z)). Hence the integrand conjugates under J, and its imaginary integral over U with every centered cutoff is zero. This does not require the compact quotient itself to admit the reflection. By linearity q(s)=2q(chi)-q(1)-q(chi_U)=2q(chi)<-674/10^6. Since s vanishes on |z|<=1/5, the integral q(s) is absolutely convergent, without any principal value treatment.

### Finite parameter energy comparison

In Zhang §8.2, replace t chi by t s in the linear matrix term and t² chi by t² s² in the quadratic term:

    B_t = I + t s Q^T [[0,-1],[-1,0]] Q + t² s² Q^T [[1,0],[0,0]] Q,

where Q is the rotation of F' at regular points. The matrix is uniformly elliptic with determinant one and agrees with I near 0. Let g_t=-log|K_t| and g_0=-log|z|. Then the weak Green equation for B_t has point mass 2pi at 0; the reference field is now I, and the reference Green function is simply g_0. Because G_t=F near 0, K_t is conformal there and |K_t'(0)|=c_0/c_t. Thus v_t=g_t-g_0 extends continuously to 0 with v_t(0)=log(c_t/c_0) and lies in W^{1,2}_0. The Green identity (8.3), now with reference g_0, follows by the same truncated Green function test; the difference B_t-I vanishes in a whole neighborhood of 0 so there is no singular residual to estimate. More explicitly testing the difference equation with v_t gives E=-(1/(2pi))∫ grad v_t^T (B_t-I) grad g_0 >=0, where E=(1/(2pi))∫ grad v_t^T B_t grad v_t. Testing the Green equation with truncations of g_t yields v_t(0)=-I_t+E, where I_t=(1/(2pi))∫ grad g_0^T(B_t-I)grad g_0. This is exactly the identity in Proposition 8.1 with the reference matrix equal to I.

Since grad g_0=-z/|z|², the linear part of I_t is t q(s) (the matrix calculation is the same as (8.4)), and the quadratic part is t² J with

    0 <= J = (1/(2pi))∫ s² grad g_0^T Q^T diag(1,0) Q grad g_0
           <= ∫_(1/5)^1 dr/r = log 5.

There are no higher-order terms in I_t. In particular, no assumption about the size of a remainder from a Taylor series or about unproved numerical convergence is needed. Combine with the geometric cap:

    log(cap/A_AG) <= t q(s) + t² J - E + 1/2 log(1+3t²/4+9t⁴/16).

For cap use R(t)/c_t itself; it is positive and a cap for every inverse disk. These statements are the fields of SignedShearInputs13; they do not assume the desired final upper number.

### Exact arithmetic

Choose t=165/10^6. Use log(5)<=5/3 (exp(5/3)>=(1+5/192)^64>5), log(1+x)<=x and E>=0. Thus

    log(cap/A_AG) <= -(674/10^6)t+(5/3+3/8)t²+(9/32)t⁴
                  < -55625/10^12.

Use exp(-D)<=1/(1+D), D=55625/10^12, and the published outward gamma enclosure A_AG<=0.47186165345268178488. Exact rational arithmetic gives A_AG/(1+D)<0.471861627206. New potential gain over revision 10 = 0.000000024657. This remains a modest improvement in absolute size, but arises from changing the deformation itself. It is contingent on the external analytic derivation, not a newly kernel-proved analytic theorem. The signed-shear bridge is registered as a documented classical-mathematics deduction rather than attributing the new construction itself to Zhang.

## Lower-bound reduction via punctured disk universal covers

Kraus–Roth, *Strong submultiplicativity of the Poincare metric*, https://arxiv.org/html/1603.06818, Theorem 1.1 (Solynin's inequality): lambda_(D1 intersection D2) lambda_(D1 union D2) <= lambda_D1 lambda_D2. Curvature -1 normalization. Iterating for distinct punctures a_j in |z|<R, the union at each step is the original disk. Therefore lambda_(D_R minus S)(0) <= (2/R) product_j lambda_(D_R minus {a_j})(0)/(2/R). The disk automorphism moving a_j/R to 0 and the elementary punctured disk density 1/(|z| log(1/|z|)) yield single-puncture reciprocal ratio p(q)=2q log(1/q)/(1-q²) = t/sinh t, t=log(1/q). This is increasing for 0<q<1 (sinh t-t cosh t<0 for t>0). The universal cover T of the finitely punctured disk normalized at 0 has |T'(0)|=2/lambda_(D_R minus S)(0) by the local-isometry identity. It is locally univalent, but need NOT be injective. Thus the derivative is at least R product_j p(|a_j|/R), which is at least R p(d/R)^N if all points have modulus >=d. With u=(1-q)/(1+q), p(q)=(1-u²) sum_{k>=0} u^(2k)/(2k+1) >= (1-u²)(1+u²/3+u⁴/5+u⁶/7). This is the external chart lemma in PunctureLower13. The existing critical_free_chart12 applies to a noninjective locally univalent cover (the inverse composition is automatically a right inverse of f). No radial alignment assumption remains.

Exact calculations using d=0.577: for <=2 distinct points in |z|<0.98 the certified strict radius limit exceeds 0.455562048368; for <=1 distinct point inside |z|<0.97 it exceeds 0.473132364337. The exact Lean exclusion theorems operate on any finite candidate set of at most two or one points, respectively, in the corresponding annulus. Bonk's critical-free disk implies that all critical points of a Bloch-normalized function in these disks lie in the annulus. Thus a cap <=0.455 requires at least three distinct critical points inside radius 0.98; a cap <=0.4719 requires at least two inside radius 0.97. The general product estimate also allows sharper bounds for nonuniform puncture radii. This is not a universal lower bound improvement. A numerical linear relaxation using only Jensen's count budget yields a worst-case lower estimate around 0.4225, below the published bound; the count criterion alone does not close the global lower-bound gap.

## Further exploration: independent strip contributions

explore_single_strip13.py numerically evaluates h/(2pi) Im integral (k'/k)^2 along horizontal midlines of lifted strips, continuing the hypergeometric triangle maps across edges. The line integral is independent of height in a strip not containing the pole, subject to vanishing end integrals; this follows by contour integration on rectangles. On the central strip the imaginary principal value is exactly zero by reflection. Two quadrature orders and truncations give consistent results; numerical tails are not certified. The largest individual coefficients in the depth-four reflection search are +/-0.000318126726. The next are +/-0.000139175211. These are independent-lift contributions, not the compact-cylinder integral. Their sign selection may offer a larger gain, but the numerical search is NOT used in the bound above. An interval bound on the entire infinite line and quadrature error is required to promote it. Requires optional numpy/scipy, not required by the verification gate.

## Status
All previously verified Lean submodules are unchanged. Revision 12 compiled 32 Lean sources without warnings/errors (the critical slit module took 660s). No local Lean executable is available. New Lean deductions and imports await kernel checking. The exact Fraction tests cover scalar inequalities only; they do not check the analytic derivation. The original literature interval and revision-10 paper-derived interval remain intact and are separately printed by the verifier.
