# Revision 15 — Three-axis deformation and coefficient/critical-point coupling

Revision 14 passed the full gate on the supplied December 2 log (36 Lean sources, 18,363 jobs, zero warnings/errors, both external certificates and mandatory bounds report). The new modules in this revision have not been compiled locally: Lean/Lake are absent. Prior source files are preserved byte-for-byte except the root import file. The following are explicit external mathematical deductions, not independent Lean proofs of their analytic premises.

## Lower: close critical triples force smaller Taylor coefficients

Let F be Bloch-normalized, and f=F'=1+a2 z²+a3 z³+… (Wikström 2026, https://arxiv.org/html/2608.17660v1, Lemma 2.1). In particular f'(0)=0 and |a2|≤1. Bonk implies critical points have modulus ≥0.577. Suppose three distinct zeros a,b,c of f have modulus in [d,e], with d=.577 and e=.5797. Fix s=.775 and H(z)=m f(sz), m=1-s². Then |H|≤1 on D; H(0)=m and H'(0)=0. With normalized zeros b_j=r_j exp(iθ_j) of H, let u_j=exp(-iθ_j) and divide H by the finite Blaschke product B(z)=∏(r_j-u_j z)/(1-r_j u_j z). The quotient g is holomorphic on D and |g|≤1: the zeros cancel and on circles tending to the boundary |B| tends uniformly to 1. We do not assume there are no other zeros. Let P0=∏r_j, P=(e/s)^3, g0=m/P0, so m/P≤g0≤1.

Define D=P/m-m/P, w=s/e-e/s, W=s/d-d/s, v=(s/e)^2-(e/s)^2, V=(s/d)^2-(d/s)^2. The logarithmic coefficients of B at 0 are L1=-∑w_j u_j, L2=-1/2∑v_j u_j², with w_j=1/r_j-r_j in [w,W] and v_j=1/r_j²-r_j² in [v,V]. Comparing H'(0)=0 gives g1/g0=-L1. Schwarz–Pick gives |g1|≤1-g0². It also gives |g2|≤1-g0²: take the even average of g and express it as a holomorphic disk function of z², then apply Schwarz–Pick at zero. Therefore |L1| and |g2/g0| are at most D. By subtracting w times the unit-phase sum from the weighted sum, |u1+u2+u3|≤δ=(D+3(W-w))/w. For three unit complex numbers, ∑_{i<j}u_i u_j=(u1u2u3)overline(∑u_i), so |∑u_i²|≤δ²+2δ. This gives |L2|≤[v(δ²+2δ)+3(V-v)]/2. Finally, comparing the quadratic coefficient of H=B g yields a2 s²=g2/g0+L2-L1²/2. Hence

    |a2| ≤ [D + (v(δ²+2δ)+3(V-v))/2 + D²/2]/s²
           < .688954 < .7.

This new Blaschke-factor argument is imported as a classical analytical deduction; Lean checks the subsequent exact scalar comparison. Distinctness is needed to divide by all three factors without assuming multiplicities.

### Couple the bound to the radial-moment argument

Wikström Prop. 4.1 (11), Theorem 1.3 and Theorem 5.1 give |a3|≤3.2888 and the radial affine minorant E+p Re(a2 e^(2iθ))+q Re(a3 e^(3iθ)) with E=.4961640, p=.0509380, q=.0092164, at r0=1/sqrt(3). Minimax over translated target centers and balanced measures as in §6 gives, for A≥|a2|, a guaranteed radius strictly below min_{0≤x≤1} E-p A x-q*3.2888(1-x²). The center placement is valid uniformly: for any obtained radius ≥.455, the maximizing center satisfies |c|≤atanh(r0)-.455<.204, while every radial projection ≥E-p-q*3.2888>.414. More generally the scalar lower bound for 0≤A≤1 is ≥E-p-q*3.2888>.414; the minimax optimum has |c|<.245, below the minimum projection, so the same reasoning applies for any smaller positive r (select the maximizing center). Bonk gives univalence on the source disk. Complete the square to get E-k-(p A)^2/(4k), k=q*3.2888>0. Exact arithmetic gives .4553668324 for A=.7 and .4605029652 for A=.5, so witness radii .4553 and .4605 respectively. With the triple bound above, a cap ≤.455 excludes three distinct critical points in |z|≤.5797, including arbitrary angular positions. This is a restricted-class exclusion, not a universal new bound. The affine minorant and coefficient cap are published dependencies, not newly certified here.

### Independent exact radial LP certificate

We independently generated a 25-row dual certificate for the centered disk in the region |a2|≤.1 (radial15.py, radial_dual15.json). This is an alternative verification experiment, weaker than the published translated-moment route for this region. For any direction u, rotate and take the real-coefficient symmetrization of f; its Taylor coefficients x_k satisfy x0=1,x1=0, |x2|≤.1 and |x_k|≤(34/25)(k+2) for k≥3 (Cauchy optimized bound and e/2<1.36). On rational sample z=(i+j\,\mathrm{i})/25 (real and imaginary coordinates specified separately) and rational unit phase η=(p+iq)/5, Re(η f(z))≤1/(1-|z|²). Truncate at N=40 and majorize the remaining series by (34/25)ρ^(N+1)[(N+3)-(N+2)ρ]/(1-ρ)^2, with a rational upper bound ρ for |z|. Integrate on [0,.577]. The exact verifier forms v_k=w_k+∑λ_j Re(η_j z_j^k) and subtracts ∑ λ_j b_j, ∑|v_k| coefficient_bound_k and the primitive tail from .577. The resulting lower estimate is .4583464206846, strictly greater than .458. This verifies a boundary radial projection inequality, not a claim about all coefficients. Bonk positivity and the centered version of Lemma 2.3 then give a schlicht disk of radius .458. Discovery uses SciPy; verification uses only standard-library Fraction arithmetic. All sample points, directions and multipliers are stored explicitly.

## Upper: three simultaneously rotated signed-shear fields

Start with the revision-13 real scalar primitive v(z), vanishing on |z|≤1/5, with differential s(z) d Im F(z) and s∈{-1,0,1} constant on each lifted face. Let ω=exp(2πi/3). The centered developing map F has F(ωz)=w_*+ω(F(z)-w_*), as used in Zhang §8.3 (https://arxiv.org/html/2610.16808v1). Define

    G_t(z)=F(z)+t Σ_{j=0}² ω^j v(ω^(-j) z).

Each rotated field vanishes on the central disk, is continuous and locally Lipschitz, and has an affine expression in the flat coordinate of each lifted triangle. On a face, DG_t relative to F is A=I+tM, M=Σ s_j S_j, S_j=R_j [[0,1],[0,0]] R_j^T with R_j rotation through 120j degrees. The 27 triples of signs give all possible face matrices; no claim is made that all combinations are realized. This construction is a linear superposition on the original developing map, NOT a composition of three unrelated quasiconformal maps. The primitive ensures edge agreement. With t=164/10^6, the exact checker proves positive determinant for all 27 combinations. It also proves the same along the linear homotopy 0≤u≤t: trace M=0, det(I+u M)=1+u² det M, so positivity follows from both endpoints. Face injectivity, orientation, and local winding degree two at each critical vertex are preserved as in revision 13. The map is quasiregular with a uniform finite distortion bound, and Stoilow factorization provides a normalized holomorphic map. Global inverse obstruction uses the triangular-face path argument (Zhang §6), not the image of just one face.

For the three unit edge vectors e_j of an equilateral triangle, the squared circumradius ratio is

    R_A²/R_0² = ∏_j |A e_j|² / det(A)^2.

The exact Q(sqrt(3)) checker proves R_A²/R_0² ≤ 1+2(113/100)t² in every case, hence log(R_A/R_0)≤(113/100)t². It also proves for the divergence-form coefficient matrix in the flat frame B_A=det(A) A^(-1) A^(-T) the matrix inequality

    B_A-I+t(M+M^T) ≤ (301/100)t² I.

The proof is exact: test both diagonal entries and the determinant of the symmetric difference matrix in Q(sqrt(3)), ordering by comparison of rational squares. All 27 pass. Rotating to the source frame preserves this matrix inequality. Each linear first-variation integral equals q(s) by the centered threefold symmetry and area-preserving rotation of the source disk. The sum is thus 3 q(s)=6 q_C≤-2022/10^6. The original Green reference g0=-log|z| is valid because all fields vanish on the central disk. The pointwise matrix inequality bounds the quadratic-and-higher remainder in the normalized Green integral by (301/100)t² log5. The nonnegative Green correction can be dropped. Consequently, subject to the external global analytic argument,

    log(cap/AG) ≤ -(2022/10^6)t + [(301/100) log5 + 113/100]t².

Using log5≤5/3 gives a negative log upper bound strictly below -166/10^9. The published AG enclosure and exp(-D)≤1/(1+D) imply cap < .471861575124. This would decrease the revision-14 candidate by .000000033980, and is a genuinely different multi-direction deformation. The exact finite face checks do NOT themselves establish existence or the global Green/face bridge. The entire analytic bridge is registered as a research hypothesis, retaining the original and all prior candidate bounds separately. The finite rotation projection identity underlying revision 14 is also implemented in Lean; the measure change-of-variables and Green PDE arguments are not fully formalized.

## Status and limitations

No new independently established global endpoint. No local Lean toolchain; new Lean files await compilation on the dashboard. The external code from Wikström's archive at https://zenodo.org/records/21975862 could not be downloaded because DNS is unavailable in this container. The new radial certificate is independently generated from the published analytic method and uses no imported certificate data. Retain all previous checks and mandatory reporting. Candidate improvements must not be promoted to unconditional bounds merely because the scalar Lean theorems compile.
