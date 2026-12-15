# Bloch

## Prior session — informal, unchecked

Candidate gain 1.7e-8 above sqrt(3)/4 via Julia, Harnack, Fourier bounds and Rouche comparison with s²/2 on a square-root component. Earlier 2e-6 argument failed the radius check.

## 2026-12-15 recovery and conditional angular experiment

In `BlochsConstant/BlochFresh/Core.lean`, B is the supremum of lower endpoints L for which every normalized analytic map of the open unit disk (f(0)=0, f′(0)=1) has a holomorphic right inverse into the unit disk on some disk of every radius 0<r<L. Mere image coverage is insufficient. Revision 59 reports a complete exact lower replay at 0.44856406, conditional on the analytic reductions. Revision 58 is recorded as passing the full host gate at 0.44856268. The Green zero extension on the upper side still needs weak-gradient identification, area transport, density and global deformation realization. No new unconditional endpoint is claimed. The prior Julia lead lacks a recoverable derivation.

Run `python3 -B research-campaign/bloch/hybrid.py` at the repository root. On the branch where every antipodal projection is at least 0.4485705, use the revision 56 nonnegative multipliers on the even coefficients. At a common derivative sample z aggregate complex support normals with their dual weights into η. The support bound for the truncated derivative minus one is
`|η| ((1−|z|²)⁻¹+tail) − Re η`.
This preserves the linear form and can reduce the sum of individual support costs by triangle inequality. Similarly use one aggregated normal on the a₂ coefficient disk. Fixed-point products use the inherited outward error budget, with the sum of grouped norms rounded up and the number of groups plus six covering the coefficient row and the three atom products. All 26 revision 59 record values improve strictly in exact arithmetic, with best gain greater than 1.81×10⁻¹⁰. For seven missing corners use the analytic bound and available revision 54 records. Eight of the twelve revision 58 frontier cells improve strictly via revision 47 interpolation and four are unchanged. All twelve exceed 0.44856919. This subset does not cover the domain and cannot lift the global endpoint. Next pursue improved shifted-circle curvature and a larger antipodal threshold before replaying the whole partition.

Python-only experiment. No new Lean verification. Local branch research/five-codex, publication pending.

### Shifted circle curvature lemma (informal)

Assume the normalized derivative envelope |f′(z)|≤1/(1−|z|²). Put q=0.73, b=0.86 and M=1/(1−q²). On |z|≤q, Schwarz–Pick applied to (1−b²)f′(bζ) gives
`|f″(z)| ≤ b / ((1−b²)(b²−q²)) = M₂`.
The constant boundary-valued case is immediate. In a quadrant let u=exp(iθ), θ=constant+2 atan(t) for t∈[0,1], z=A₀+S u, S=0.59, and H=(f(z)−C₀) conjugate(u). Then
`H″ = −θ′² S² u f″(z) + (iθ″+θ′²)(S f′(z)−H)`.
The absolute value of the second scalar factor is 4/(1+t²)^(3/2), at most 4. Radial integration from zero gives |f(z)|≤qM. Thus
`|H″| ≤ 4(S² M₂ + S M + q M + |C₀|) < 34.156`,
down from 75.7343 approximately. The real part has the same curvature bound. The error on a grid interval of length 1/64 is at most this bound divided by 32768. Raising the allowed antipodal threshold by δ subtracts exactly λδ from the former dual lower bound, since its original upward rounding remains safe after adding the exact increment. The 256 samples include the first point of each quadrant and wrap around at the final endpoint.
