# Expanding the shifted angular supports

OpenAI Codex. Continue the argument of inverse_stationary.md.
For a replacement shifted sample, the dual no longer uses only
directions of positive mass in the original witness. The numerical
optimizer receives every available distinct constraint from the
base and extra rows, the upper bound on the antipodal projection
and its signed stationarity equation. An expanded cone permits
all previous proposals. The optimizer output explains the choice
of multipliers only. Run python3 -B inverse_support.py to generate
proposals on the fixed support pool, targeting .44870.

The accepted inverse_support.json file encodes fourteen witnesses.
For each sample the first two integers give the nonnegative
antipodal multiplier and signed derivative multiplier, followed by
an array of constraint indices and their positive integer weights.
All multipliers have denominator 10¹⁴. The exact replay via
python3 -B inverse_extended.py uses the old outward rounding,
coefficient boxes and Parseval penalties, with sample constraints
reconstructed from their indices. The reference price is rounded
down to an integer multiple of 10⁻¹⁶. Reflect the prices as
before and reprice to .448705. The 26 arcs in CHAIN satisfy the
unequal endpoint criterion at offset .036. Thus this shifted
branch alone permits .448705 with target center .115i.

The complete joint endpoint also requires the complementary
angular branch. This is an informal reduction with exact rational
checks on the displayed witnesses. No Lean certification is claimed.

## Closing the rim

At the matched threshold .448705 the original interpolation test
of inverse_stationary_cover.py leaves two adjacent strip intervals
from 31/80 to 2/5. Their vertical parameter v lies between .974995
and 1. Replace both intervals at once using a larger rectangle
with v between .95 and 1. At v=.95 the two endpoint prices of the
horizontal interval are recomputed by point_lower52, using the
nonnegative dual coefficients of inverse_rim.json in units 10⁻¹⁴.
Only the original sample directions and coefficient inequalities
are needed here. The antipodal multipliers at the two corners are zero.
To generate proposals from scratch use inverse_rim.generate in a
copy without the JSON file. No optimizer is needed for verification.

For a vertical threshold A≤.44916, the price is at least A on
v=1. Let M be the vertical curvature cap from moving.envelope.
The new horizontal lower bound at .95, including the horizontal
curvature penalty, is at least .44916+M·.05²/2. Thus interpolation
over the whole interval leaves at least A. The same method of
rotating the configuration as in moving.py applies because a
horizontal lower bound holds at every common orientation.

The argument still uses inverse_band.band for the left edge
and inverse_stationary_cover.strip on the remaining strips. The
904 interior cells outside the band use the previous repricing
and two-sided bridge checks with the new threshold. This gives
a joint conditional bound .448705 under the hypotheses stated
in inverse_stationary.md.
