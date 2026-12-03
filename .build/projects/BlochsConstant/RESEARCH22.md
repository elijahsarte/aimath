# Revision 22 — finite affine envelope and uniform distortion

Revision 21 strict build gate passed on Windows: 51 Lean files, 18,393 jobs, zero warnings/errors and ten registered exact checkers. The current revision has not been compiled locally; Lean is unavailable here. No new global endpoint is claimed.

## Lower: a finite affine envelope, without additional angular LP solves

Use R=147/250 throughout. Wikström (arXiv:2608.17660v1, Lemma 2.1 and Theorem 1.3) gives |a2|<=1, |a3|<=3.2888 and the coefficient growth bound used in revisions 17–21. The rotational real symmetrization of a Bloch-normalized derivative also obeys the normalization and coefficient bounds. Each of the 15 new affine minorants is an independently rationally checked bound of the form

    projection18(F,u) >= E + P Re(a2*u^2) + C Re(a3*u^3).

The LP search used the union of the previous two radial dual row sets, with adaptive supporting planes, at the 15 values s=0,.05,.1,.15,.2,.3,.4,.5,.6,.7,.8,.9,.95,.98,1. It fixes the two real projected coefficients to -s,-3.2888(1-s²) for discovery, not as assumptions of the final certificate. The final dual rows are checked by moment21.affine on the whole coefficient box (all coefficient residuals paid for, all Taylor tails rounded outwards). The 15 rational intercepts were rounded below the independently recomputed exact intercepts. A floating-point search is not a proof. See affine_scan22.py and affine_envelope22.json.

For any balanced triple, put s=|nu2|. The elementary moment derivation in RESEARCH21.md gives |nu3|=1-s². Therefore for a function with |a2|<=A, |a3|<=B, averaging any of the 15 valid affine inequalities gives

    jointProjection18 >= E - P*A*s - C*B*(1-s²).

All P,C are positive. Take the maximum of these lower bounds. To certify a whole s interval, partition it into pieces of width <=1/1000, minimize each quadratic exactly at its clamped vertex on that piece, and take the maximum of those 15 minima. This is a rigorous *lower* bound on the minimum of the envelope; the converse minimax interchange is not used. envelope22.py checks every rational interval and rejects the data if any required piece falls below 448503/1000000. On the unrestricted published coefficient box, the band 0<=s<=.563 has certified lower bound .4485135376575166 (decimal for orientation only). The intermediate and high moment ranges are not all certified. Old moment and antipodal certificates still apply.

The same envelope covers the nine coefficient boxes (A,B)=(.91,3.2888),(.92,3.16),(.94,2.88),(.95,2.76),(.96,2.65),(.97,2.50),(.98,2.31),(.99,2.12),(1,1.70), for *all* balanced triple moments s in [0,1]. The checker independently verifies all 9000 intervals. The weakest of the nine minima is >.448507416. By minimax and the radial winding theorem, these boxes guarantee a schlicht disk of radius .448503. The remaining function space is outside their union. This is not a global lower bound. Envelope22.lean imports only the exact projected inequality on these domains, derives the regional disks and narrows the remainder theorem using revision 21. No numerical bound on the omitted region is assumed.

Conservative angular area: preserve the previous 365 LP cells; classify the old remainder using the original moment bands, then split uncertain cells up to four additional levels and test the rational squared moment enclosure against (.563)^2. Exactly 144 new cells, of area fraction 283/3840 of the original positive rectangle, are certified. The total resolved fraction is 757964009/960000000 (78.95458427%); the remaining fraction is 202035991/960000000. Some additional cells are geometrically redundant and counted separately. This measures original rectangle area, not fraction of all functions and not a proof of full angular coverage. The remaining cells are now smaller, so their count can increase even as their total area decreases. adaptive_cover22.py additionally skips the new moment band in continuation searches. It does not automatically promote discovered data to Lean. Discovery requires existing global scipy/numpy; verification uses standard-library arithmetic only.

## Upper: uniform distortion and Green comparison

Use the same F and three rotated signed fields as RESEARCH15.md, derived from Zhang arXiv:2610.16808v1 §§3,4,6,8. On a face, A=I+tM, M=sum_j s_j S_j, s_j in {-1,0,1}. Write the real-linear map A(z)=alpha*z+beta*conj(z). Then Re(alpha)=tr(A)/2=1, while

    |beta|²/t² = ((M11-M22)²+(M21+M12)²)/4.

The exact Q(sqrt(3)) arithmetic in distortion22.py checks this expression <=1 on all 27 sign triples; the maximum is exactly 1. In particular |alpha|>=1, so |mu|=|beta/alpha|<=t. The ratio is invariant under precomposition by the regular conformal derivative of F. At critical vertices and edges (a null set) the a.e. Beltrami condition does not need a value. All face determinants are positive, including the homotopy as in revision 15. For t=41/250000, the uniform dilatation ratio is at most 250041/249959 < 1.000329. The same algebra gives the bound for any 0<=t<1 whenever the same face coefficient bound is used. In particular, once the continuous locally Lipschitz global primitive is realized, the distortion bound supplies the required uniform quasiregularity and Stoilow can apply. It does not assert that arbitrary sign assignments realize that primitive. This is a precise quantitative ingredient, rather than a new final upper candidate.

For the Green step let g0=-log|z| and g=-log|K(z)|, v=g-g0. If the actual primitive is the identity deformation near 0 and K is the normalized quasiconformal solution, then the reference matrix is I near 0, the coefficient difference has support away from 0, and the regular difference is v(0)=log(N/c0), N=|H'(0)|. Let I be the normalized comparison integral of (B-I) against grad g0 twice, E the normalized B-energy of v, J the normalized mixed term grad v·(B-I)grad g0. The difference weak equation, tested with v, gives E=-J. Testing with truncated g and passing to the limit as in Zhang Proposition 8.1 gives v(0)=-I-J. Therefore log(N/c0)=-I+E and the nonnegative energy is retained. DistortionGreen22.lean proves the scalar consequence and connects it directly to the compiled raw-map normalization witness. Establishing the weak equations, trace, limiting tests and actual global factorization of this specific construction is still an analytic obligation. No new upper hypothesis is registered and no candidate endpoint is promoted.

## Verification policy

Preserve all previously verified submodules. New Lean files pending compilation; no local Lean toolchain. Exact checker, new focused regressions, source/ZIP hashes and incremental install are separately tested. The literature interval remains unchanged.
