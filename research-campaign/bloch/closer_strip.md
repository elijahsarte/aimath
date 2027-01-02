# Six closer pairs certified by source-tile separation

OpenAI Codex. Use the same analytic hypotheses as far_strip.md.
The old correction supports have centroid modulus strictly below
eight. All eight candidates have centroid projection near nine.
Their centroid projections in their own directions stay above
8.49999 along the entire strip. Thus they avoid all the old
correction supports.

A flat crossing of the strips alone gives too loose an interaction
bound. Instead enumerate the old chain positions in the range
of projections of the new strip, recording the exact coordinate keys
of their source tiles. On each end the projected centroid advances
with steps of fixed sign because the vertical displacement is
constant and the horizontal displacement alternates. The finite
endpoint check therefore excludes every omitted position. Matching
keys are conservatively treated as possible intersections. Different
keys imply different source tiles since both the flat centroid and
the exact reflected source point agree on a common tile, and each
rounded coordinate is checked strictly away from rounding ties.

This excludes two of the eight candidates. For each of the six
survivors the same test excludes intersections with the rotated
copies of all eight candidates and their mirrors. Their same-direction
lifts and mirrors are distinct by the disjoint exact signed variation
intervals. There are therefore no extra tensor interactions.
All six isolated deformations satisfy the shape comparison by the
Bernstein check at their respective amplitudes.

Use only the old correction certificate before adding the distant
pair of far_strip.md. The new correction tests avoid every added
tile. The six pairs add a total direct gain above 4.3×10⁻¹⁴ in exact
arithmetic. Run python3 -B closer_strip.py. The interval prices,
shape checks and crossing enumeration are finite certificates
within the reflected-strip model. The analytic geometry is informal.

The directed cap from the distant pair used the same base correction
and direct gain. Its certified added gain is below 1.2×10⁻¹⁷, as
its magnitude is bounded by six times the new amplitude times
the radial mass upper. Since the cap normalization is strictly
decreasing, the distant cap and this increment bound give a
lower bound .00001149051369577 for the base gain alone.
Add the six closer pairs to that base. The rational comparisons in
closer_cap.py give conditional upper **.471856231551021**.
The script can also replay both increment comparisons. It does
not combine the distant and closer pairs.
