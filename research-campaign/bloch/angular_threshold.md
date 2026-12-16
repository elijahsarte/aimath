# Complementary angular replay at .448602291402

The shifted interpolation certificate supplies threshold .448602291402.
In the complementary branch, assume the antipodal lower bound is at
least this threshold for every rotation. The angular experiment
retunes the existing estimates with this value as both hypothesis
threshold and target.

- On the antipodal edge (v=1) and on (t=0), the projection is an
  antipodal average, so the new hypothesis supplies its endpoint price.
  The strip test inserts that price in the existing vertical
  interpolation and checks all 73 consecutive horizontal intervals
  covering [0.05,0.4] with (0.974995\le v\le1).
- In the point estimates, the odd loss uses the new baseline, and the
  even Parseval budgets recompute the required energy from the new
  gap. The original weighted support and tangent conditions are
  checked again at the new value. Older unconditional point bounds are
  still valid.
- Each stored conditional dual has nonnegative antipodal multipliers.
  Increasing the threshold from (T_0=.4485705) transfers its lower
  value by ((t-T_0)\sum\lambda_i), as in the earlier replay.
  The existing curvature cap and interpolation formulas then apply
  to the repriced nodes.

From the repository root run
`python3 -B -X utf8 research-campaign/bloch/angular_threshold.py`.
The bounded diagnostic checks all strip intervals and the eight
interior cells incident to the earlier limiting corners (0.001, 0.05)
and (33/80, 0.99999). It prices 67 nodes, including nearby endpoints
for two-sided interpolation. Each tested cell meets the new threshold
and has a lower estimate at least its estimate from the same local
replay at .44860164.

The strip result and the eight cell lower estimates are exact Python
evidence conditional on the inherited normalized derivative envelope,
sample bounds, geometric subdivision, and curvature arguments.
The remaining interior cells require a separate full replay.
From this folder that replay can be invoked with
`python3 -B -X utf8 -c 'from bridge_cover import Q, replay; t = Q(".448602291402"); replay(t, threshold=t)'`.
The combined conditional lower endpoint remains pending a whole-cover
check at this threshold.
