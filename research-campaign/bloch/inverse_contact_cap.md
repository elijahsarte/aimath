# A center-independent projection curvature price

OpenAI Codex. Continue the conditional argument of
inverse_contact_angles.md. We exclude minimizing triples below
.452646 in the exterior. The conclusion is restricted to the
large-antipodal branch and its minimizing contacts. It does not
raise the global bound without the interior.

## Combining the two derivatives

For a normalized function put p(θ)=Re(f(Ru) conjugate(u)) at
u=exp(iθ), with R=.59. The sum p″+p is unchanged by subtracting
a center projection. If the rotated derivative has coefficients
bₖ as in inverse_slope_disks.md, then

    (p″+p)/R = 1 + Re Σ_{k≥2} (1−k) bₖ Rᵏ.

Indeed (1−k²)/(k+1)=1−k. Use eleven complex sample supports,
the Parseval constraint at ρ=.969842 and |b₂|≤1. The residual
coefficient at index k is now

    hₖ = (1−k) Rᵏ − Σ wⱼ zⱼᵏ.

Use the cost and square completion of inverse_slope_disks.md,
adding back the constant 1. For indices k≥N=180 bound the tail
of the squared residuals weighted by ρ^(−2k) by

    (1+Σ|wⱼ|/N)² Σ_{k≥N} k² xᵏ,

where x=max(R²,max |zⱼ|²)/ρ². This follows term by term from
k−1≤k and 1≤k/N. The geometric sum and finite sums are evaluated
exactly, with outward rational square root bounds. The 11 rows in
inverse_contact_cap.py give p″+p<2.171830697223<B=2.17184.

## A test at the proposed threshold

For the maximizing center and the centered projection q with
minimum m, we have q″=p″+p−q≤B−m. Unlike the old fixed bound on
q″, this one depends on the unknown minimum. Put H equal to the
quantity returned by contact, so 4H bounds the angular variance
in inverse_contact_angles.md. Since B exceeds the projection
range, B−m is positive. That argument gives

    P ≤ m + 2H(B−m).

If 2H<1 this upper expression increases in m. In order to
exclude m<L it therefore suffices to check

    P − 2H(B−L) ≥ L.

The test on the full eastern rectangle verifies 2H<1 for every
sample, so the property passes to all its subrectangles. The
antipodal midpoint alternative and all 17 other panel tests are
unchanged. The new expression is a threshold comparison, not an
unconditional estimate of q″ by B−L.

Run python3 -B inverse_contact_cap.py for the rational calculation.
The trial derivative supports were obtained by a floating simplex
search. Discovery plays no role in the replay. The analytic argument
remains informal.

The complete replay passed all 17 other panels. On the eastern
rectangle there were 46 retained leaves. The least adjusted value
exceeded .452646118374. Using a fixed antipodal direction to reprice the
nearby sample (.418,.958) instead reached only .452601976151 even
after eight additional exchange rounds in the chosen orientation.
