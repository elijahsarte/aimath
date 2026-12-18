# Stationarity at the antipodal minimum

OpenAI Codex. In the shifted branch of inverse_angular.md, choose a
direction attaining the minimum of P on the compact circle. Rotate to
make this the positive real direction. Now P(1)≤A and additionally

    0 = dP(exp(iθ))/dθ at θ=0
      = Re Σ_{even k≥2} ik aₖ R^(k+1)/(k+1).

Here f′(z)=1+Σ_{k≥2}aₖzᵏ. Termwise differentiation is valid since
R<1. Conjugate the input and output and negate both to reflect in
the imaginary axis. This leaves P(1) unchanged and reverses the
sign of the derivative, preserving both constraints.

For any real β, add β times the derivative to the shifted sample
objective in the lower dual calculation. In a Taylor expansion
through N, the omitted part has magnitude bounded by
|β| R tail(R), using k/(k+1)≤1 and the same derivative coefficient
boxes as shifted56.py. At even k, combine this with the existing
antipodal multiplier λ≥0, obtaining complex coefficient

    (λ + ikβ) R^(k+1)/(k+1).

This is accumulated as a single outward-rounded rational product.
The existing error budget of shifted56.py still works. The signed
term adds no power-rounding error because its rational coefficient
is constructed directly, and does not increase the number of
rounding steps at any degree. The code additionally includes |β|
in the total weight for the power estimates. All sample rows
retain nonnegative multipliers, reconstructed directions, derivative
tails and the existing residual penalty. This argument is informal.

## Two replacement sample rows and a sparse circle

For a chosen original shifted sample i, retain its derivative sample
indices and coefficient rows. Vary all nonnegative weights, λ and
the signed β. The hint function in inverse_stationary.py uses a
numerical proposal only. To reconstruct the two proposals, run
`python3 -B -c "from inverse_stationary_gate import search; print(search([54,246]))"`.
The hint uses the older conditional level .448602319615 and a
Parseval weight at radius .95. It omits the tiny β tail charge
and does not determine validity. The file inverse_stationary_gate.json
stores the two accepted proposals as integers in units of 10⁻¹⁴,
first λ and β then the sequence of weights in the order of the
original dual. The exact calculation includes both tail charges.

The replay lowers each objective at the reference threshold .4485705
and reprices to .44862 by subtracting λ times the difference. The
reference value itself need not be a valid lower bound at .44862.
All other samples used keep the earlier shifted56.py reconstruction.
The two new sample records are reflected just like the originals.

In the search, the vertices are the 508 ordered reflected directions,
with the initial vertex repeated at the end. Within one quadrant,
connect an earlier vertex to a later one whenever the two lower bounds
support the interpolation on the whole intervening arc. This makes it
possible to omit many weak samples. The path routine uses a sufficient
quadratic test and short jumps to suggest a path. Only its final
witness is needed. The strict replay in inverse_stationary_gate.py
tests 30 arcs from the listed increasing CHAIN starting on the
positive real axis, including every subsequent quadrant boundary.
Neither path optimality nor uniform original spacing is needed.
On each closed arc, monotonicity of the imaginary coordinate and
the formula for the angle difference give the same curvature cap
and width bound used by mirrored_shift.py. The existing exact
unequal-endpoint comparison checks all 30 arcs at common threshold
and target .44862 and vertical offset .045. The target center is now
.106i. This changes only the shifted branch.

## Joint comparison

For the complementary branch the antecedent is still an antipodal
lower bound for every direction. The band estimate in inverse_band.py
applies since .44862≤.449391691068. For each of the 73 consecutive
strip intervals not already included in the band, interpolate along
a horizontal interval at v=.974995, .95 or .9 containing the whole
horizontal span. Use the moving curvature cap of moving.py. Then
interpolate vertically from that lower bound to the edge price
.44862 at v=1. The new script checks the entire vertical interval,
so the old strip is included. The 904 interior cells outside the
band pass using the same point and two-sided interpolation tests as
in inverse_hardy_cover.py. This is independent of the stationary
condition used in the other branch.

Together the two branches give the conditional endpoint .44862.
This relies on the informal analytic hypotheses and the exact
arithmetic of the two commands below, plus the previously checked
coefficient inputs and the normalized-class reduction detailed in
inverse_angular.md and lower_angular_complete.md. No new Lean claim.

    python3 -B inverse_stationary_gate.py
    python3 -B inverse_stationary_cover.py

## Tightness for the listed 30 arcs only

The exact inverse_chain.py checks pass at .448620279150 with vertical
offset .0454686015842. At the next grid value .448620279151, arcs
8 and 15 (zero based) both fail at this offset. On arc 8 both endpoint
imaginary parts are positive, so decreasing the offset cannot repair
that failure. On arc 15 both are negative, which rules out any increase.
The test accepts monotonically with the endpoint values. This excludes
every vertical offset in this particular gate at the next grid value.

The same exclusion holds up through .449. In fact all λ are nonnegative
so a higher threshold can only reduce endpoint values. All caps C are
above .449. For a fixed adjusted endpoint B<C and target L, the margin
2(B−L)/(C−L) decreases with L. For B≥C the margin clipped to 2 remains
2 at lower targets. Thus a higher feasible common level would imply
feasibility at the excluded grid value. This is an obstruction to a
particular finite comparison with the current witnesses. It does not
rule out new sample weights, different arcs or better analytic bounds.

## A second chain

Use `search([50,59,251,242])` in inverse_stationary_gate.py to
reconstruct four additional sample weight proposals, with the same
procedure and storage scale. The exact verifier in inverse_bridge.py
uses the replacement prices at samples 50,59,242,246,251. Sample 54,
used by the previous chain, is now omitted. The four new samples
and prior sample 246 are used among 21 source positions in a 30-arc
chain. Reflection supplies the other positions. The common shifted
threshold and target check passes at .44864 and offset .04. The
target center is .111i. The same quadrant comparisons and
unequal-endpoint proof apply to the new increasing sequence of
angular breakpoints.

Run python3 -B inverse_bridge.py for the two branches at .44864.
The complementary angular replay uses the same strip proof and
904-cell interior test described above, now evaluated at the new
common level. Both pass. The result is conditional on the previously
listed analytic hypotheses and does not promote any Lean endpoint.
