# Revision 34 — Adaptive moment cover and sharp Green ellipticity

Host revision 33 completed 18451 Lake jobs with zero warnings and errors, and all exact certificates passed. The confirmed hybrid lower endpoint is 0.44851356.

## Lower track

Adaptive refinement at 0.4485138 removed four weak LP leaves and revisited sixteen high-moment leaves. Ten new rational corner duals, ten accepted replacement LP leaves and fifteen high-band leaves cover all twenty parents exactly. The full partition contains 1278 LP leaves, 15 high-band leaves, 144 low-band leaves and 51 geometrically redundant leaves; 244 closed slabs and 75 merged LP rectangles. Exact replay of 1674 corners passes, with minimum LP projection approximately 0.44851382140184476, high-band bound 0.448514234972996, low-band bound 0.44851596258277604. The high moment floor is 999998330529/1000000000000. Discovery is heuristic; only the final rational verification is authoritative. The stronger global target requires host compilation, named theorem audit and external replay. The certificate bridge is not kernel-only.

## Upper track

For symmetric T=[a b;b c], determinant one, N=x²+y² and E=vᵀTv, direct expansion gives tr(T) E N - E² - N² = (x(bx+cy)-y(ax+by))². The revision-33 trace cap therefore implies [(1+k)E-(1-k)N][(1-k)E-(1+k)N] ≤ 0. Since E,N≥0 and 0≤k<1, the factors cannot both be positive or both negative, which yields sharp two-sided ellipticity (1-k)/(1+k) N ≤ E ≤ (1+k)/(1-k) N. This uses actual Stoilow/raw derivative data and no added upper axioms. The bound improves the previous conservative lower coefficient near 1/2 to approximately 0.999632. It is optimal for diagonal tensors with eigenvalues K,1/K. Exact Q(sqrt(3)) checks cover 27 faces and 675 vectors, and five rational diagonal extremizers. Weak Green equations, integrability, actual global raw construction and trial residual remain open. No unconditional upper improvement is asserted. Lean is unavailable in authoring environment; compilation remains a host obligation.
