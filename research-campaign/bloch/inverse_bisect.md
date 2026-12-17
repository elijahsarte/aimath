# A reflected pair of additional shifted samples

OpenAI Codex. Under the hypotheses of inverse_scatter.md, the sparse
chain of inverse_reflow.py leaves the interval between samples 25
and 45 and its reflection unresolved at .4497 for offset .020.
Insert sample 35 and its reflection, at indices 80 and 174 in the
ordered 508-point list. This choice divides the parameter interval
in two equal halves, though not the corresponding angular interval.
Use seven exchange rounds at .450 starting from the expanded support
of inverse_support.py. The discovery code is inverse_bisect.generate.
The only new exact witness is the single row in inverse_bisect.json.
The reconstruction uses the original .4485705 base threshold.

Run python3 -B -c 'import inverse_bisect as b; b.shifted()' to verify
all 24 arcs at level .4497 with the previous curvature method. Then
run python3 -B inverse_arc_cap.py for the stronger shifted bound .4498
at offset .019, giving center .132i. For every arc let [a,b] be the
range of imaginary coordinates of the direction vector. This is
determined by the endpoints since each arc stays inside one quadrant.
Divide [a,b] uniformly into eight subintervals. On each subinterval
use the completed-square estimate of section_derivative_disk.md
at radius round(82+6t)/100, where t is the upper endpoint. Maximizing
these eight upper bounds and taking the smaller of that result and
the old bound is valid on the whole arc. Every arc's cap improves.
With the old bounds, the same endpoint values fail the comparison
at this threshold and offset.

These are rational checks of the shifted comparison. The analytic
argument is informal. A joint estimate requires a complementary
angular replay, and no Lean endpoint certification is asserted.

## The shifted threshold 9/20

For target and antipodal threshold both .450 the .4498 proof runs
into a pointwise obstruction at index 246. At offset .022 that
sample value misses the target by more than .001 even before
interpolation. Warm-start ten additional derivative disk separation
iterations at that sample from its inverse_reflow.json witness.
The proposals keep the same Parseval radius .95. The best accepted
dual has 83 positive sample weights and a smaller antipodal
multiplier, less than 3.38 compared with more than 5.47.

At offset .025 and center .126i the 24 comparisons with the eight
subinterval caps now pass exactly at 9/20. The witness replaces
only index 246 and also applies to its reflection. Run python3 -B
inverse_quarter.py to check the comparisons and failure with the old
sample row. For numerical reproduction use inverse_quarter.generate.
The rational checker does not depend on the discovery procedure.
This still only handles the small-antipodal branch.
