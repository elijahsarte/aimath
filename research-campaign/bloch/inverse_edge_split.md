# Decoupling the case split from the goal

OpenAI Codex. Retain the hypotheses of inverse_quarter.md and
use the same antipodal split throughout. Put S=.4516837196 as
in inverse_edge_integral.md and seek a smaller target L=.451657.
The small-antipodal branch already yields S. In the other branch
each antipodal projection is at least S. This permits every
hybrid angular witness to be priced at S, even when certifying
a conclusion at L.

The anchor comparison for t≤3/40 certifies S, since its cutoff
minus threshold is affine with negative slope and it passes at
.452546. Use the angular strip decomposition of inverse_edge_strip.py.
In each interval of the upper strips interpolate horizontally on
the lines at .9 and .95, adding .975 whenever t≥.3. The last
height one has the exact lower bound S by assumption. For every
consecutive pair of heights use the unequal-endpoint interpolation
of inverse_slope_cover.md. On the final segment of length D with
lower line floor A and cap K, the quadratic lower bound at
relative position u is

    (1−u) A + u S − K D² u(1−u)/2.

Minimize on the closed unit interval. The earlier sufficient test
A≥S+KD²/2 would give S everywhere. For our smaller goal L a small
interior dip is affordable. All the vertical comparisons pass
directly without a tangent estimate, with minimum above .45165739.
The small left rectangle below .9 uses the same interpolation on
its two horizontal edges.

Run python3 -B inverse_edge_split.py. The analytic reductions are
informal. These comparisons leave the 828 interior cells separate.
