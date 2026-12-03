# Revision 23 — Sharper angular interpolation and primitive sum

Revision 22b passed the supplied Windows log: 53 Lean files, 18,397 jobs, zero warnings/errors, eleven external exact checkers and all arithmetic checks. This revision is not locally Lean compiled. No new global bound is claimed.

## Angular curvature

Write g=F' and Q(θ)=F(Ru)/u, u=e^(iθ), R=.588; P=Re Q. Use F(0)=0, |g(z)|≤1/(1-|z|²). The exact affine plane at index 7 of affine_envelope22.json gives P≥.42048641056 for all directions (using |a2|≤1 and |a3|≤3.2888 from Wikström). The integral of 1/(1-r²) on [0,R] is bounded above by the 100-piece rational right-endpoint sum, .676165215543581. Thus |P-.55|≤.13.

Schwarz–Pick applied to g(sζ)/C, s=4/5, C=1/(1-s²), gives |g'(z)|≤Cs/(s²-|z|²) when |z|<s. The identity Rg(Ru)-Q=∫₀ᴿ r u g'(ru) dr follows by integration by parts. Differentiate Q: Q'=i(Rg-Q), Q''=-R²u g'(Ru)+Rg-Q. Bounding the integral by a 100-piece rational right-endpoint sum gives |P'|≤.88 and |P''|≤3.49. The exact unrounded intermediate upper estimates are approximately .876471558 and 3.487531316. This uses Schwarz–Pick for bounded analytic maps, not an assumption on derivative positivity. It does not require a new bound on |a3|.

Use the weights and their pure derivative bounds wt,wtt,wv,wvv in RESEARCH19.md. Since the weights sum to 1, their second derivatives sum to zero: subtract .55 from every P in the weight-second-derivative terms. With M0=.13,M1=.88,M2=3.49, the same product-rule estimate now gives

    Ht=4*wtt*M0+16*wt*M1+4*M2+4*T*M1
    Hv=4*wvv*M0+16*wv*M1*T+4*T²*M2+4*T³*M1.

T is the right endpoint of the cell in t. On the whole domain T=.6 these are 28.44748828125 and 11.2992256640625, instead of 64.9957766984 and 23.6815271446. Use endpoint-aware quadratic interpolation from revision 20. All scalar checks are exact rational arithmetic. The classical Schwarz–Pick and interpolation argument are external mathematical ingredients of the certificate, not a Lean reconstruction.

## New numerical cells

search23.py performs LP discovery with additional rows from the five closest previously accepted corner duals, using only their positively weighted extra rows. Those rows are ordinary valid half-plane constraints on g, so they are valid at any new angular configuration. The base rows are regenerated at the new configuration. Search output is not a proof: fast_dual21.point_lower independently checks the exact nonnegative rational multipliers and all Taylor tails. Two discovery batches, 32 and 40 points, resulted in 49 new whole cells, covering exactly 143/3000 of the original rectangle. 59 new dual records plus 49 existing corner records are required; the weakest cell lower bound exceeds .44850571006. Ten merged rectangles represent the same union in Lean. cover23.py checks all necessary duals, the independently justified curvature constants, containment in the revision-22 unresolved partition, and matching Lean cell data. Combined coverage is 267908003/320000000, or 83.7212509375%; remaining fraction is 52091997/320000000. This is conservative rectangle area, not proportion of functions. No global proof. The new registered external certificate imports only the additional cells. The new Lean theorem reduces the outstanding region further.

Optional continuation: python -X utf8 search23.py --budget 100 --workers 3. It saves new point records atomically to search23_results.json, uses the packaged extension as a starting point, and never automatically updates the hash-registered certificate. Discovery uses globally installed SciPy/NumPy; verification uses standard library only. The other independent replay remains available. The search does not subdivide new cells or retry previously sampled failed corners; adaptive_cover22 remains available for further adaptive search.

## Upper: actual combined primitive algebra

Zhang arXiv:2610.16808v1 §§4,8.1 provides the individual continuous shear and compact-cylinder primitive. The proposed signed field is 2u_C-u_All-u_U, all three based at the chosen regular center. On the central lift their primitives agree, hence the signed field is zero. Rotation transports that cancellation to the common central neighborhood. If the three rotated fields are continuous and have the stated affine expressions on a face, the explicit global sum G=F+t(V+W+X) is continuous, equals F wherever all three fields vanish, and has precisely the sum of their linear parts and translations on each face. PrimitiveSum23.lean proves these statements from the constituent primitives without new axioms. This avoids assuming a separate global continuous G with independent per-face translations. The actual rotated primitive data, local Lipschitz regularity, quasiregular factorization, chart/branch construction and weak Green identities still need verification for the same map. No upper endpoint is promoted.
