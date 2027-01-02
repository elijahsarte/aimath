# Sharing prices at the common boundary

OpenAI Codex. Work at the 32-arc split S=.4519689174 used by
inverse_edge_full32.md. The large-antipodal assumption is strong
enough for all the interior prices. The bottom sides of several
outer rectangles at height 9/10 are also edges of interior cells.
Reuse those interior prices before the extra bridge sweeps and
take maxima with any new prices from dual rows at these positions.

Do this for [1/5,1/4], [1/4,11/40], [3/8,2/5] and [2/5,17/40]
between heights 9/10 and 19/20. Use the vertical velocity argument
of inverse_edge_velocity.md. Its formulas for weights and angles
remain valid here since all denominators stay positive and all
three weights are nonnegative for 0<t≤17/40 and 9/10≤v≤19/20.
On each of eight equal transverse bands choose the midpoint
minus .12 for the common velocity parameter. Take the maximum
of the four bounds on equal vertical subintervals. Keep the same
velocity on all four to obtain a single second derivative bound
for the entire height. Use the horizontal quadratic interpolants
as before. Each bound may be maximized with its old counterpart.

The two rectangles adjacent to t=1/4 now pass .45266. The
rectangle at the largest t passes .45192238. These are conditional
exact Python checks using a recovered rational interior table.
