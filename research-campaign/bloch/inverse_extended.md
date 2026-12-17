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
