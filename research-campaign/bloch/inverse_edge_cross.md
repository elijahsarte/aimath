# Joint interpolation from anchors beyond both weak arcs

OpenAI Codex. The small-antipodal shifted comparison reaches
.45233 with a fixed vertical offset .0175. Keep the analytic
hypotheses of inverse_edge_real.md. The full angular comparison
remains separate. This argument has two new features.

## Optimizing the sum before any dual constraints

For the two functions f and its conjugate reflection g use the
shifted sample objective of inverse_stationary.md. The lower
bound needed concerns a sum of projections at two directions
j,k on these respective maps. The derivative coefficients used
by g are the conjugates of those used by f. Thus if the
respective complex coefficients in the two real linear forms
are v_n and w_n, the sum uses

    Re((v_n + conjugate(w_n)) a_n).

Compute v and w directly from the two indicated shifted points
on the extended grid, regardless of the source indices used for
the old separate bounds. The two real constants add unchanged.
Use one joint support problem with one sample dual vector and
one pair of antipodal multipliers. Charge the signed stationarity
tail and the ordinary antipodal tail once, and the primitive tail
of the shifted objective twice. In the fixed-point outward error
bound include both objective terms and their two units of weight.
The norm and box constraints are those of one map. This allows
the two original residuals to cancel before deciding which
support contacts are useful. Applying the old separate dual
vectors first leaves much less freedom.

The four anchor pairs are the Cartesian product of {269,272}
and {490,493} in the 508-direction indexing. The numerical hint
optimizes over the initial sample rows and two rounds of violated
rows. It searches at .4522. Every price is recomputed at .45233
from the stored witnesses. Use the real diagonal witnesses of
inverse_edge_real.md at this same increased threshold as well.

## Comparing to an anchor outside an arc

Let T=.45233. As in inverse_edge_boxes.md assume both shifted
tests fail and choose global minima. Each minimum must lie on a
weak arc. Sort these arcs by exchanging f and g when necessary.

If the first minimum lies in arc i, choose any grid vertex a
and take the chain of arcs joining i to a, including i, without
wrapping through the start of the grid. Write W for the sum of
their angular width bounds. Skip the anchor for W>1. The maximum
C of the support caps on this chain bounds the projection plus
its second angular derivative throughout the chain. Moving the
target center contributes zero to that sum. Write d≤W for the
distance from the minimizer to the anchor along this chain.
Variation of constants from the minimizer gives an upper bound
on the uncorrected projection at a of

    T + (C−T) W²/2 − .0175 y_a.

Indeed cos d>0, the first derivative at the minimizer vanishes,
and the kernel is nonnegative on [0,d]. Use 1−cos d≤d²/2.
The same argument applies independently to the second minimizing
arc and its anchor. If even one joint anchor price exceeds the
sum of these two upper bounds, the corresponding pair of arcs
is excluded. The anchors may lie strictly outside the two weak
arcs. This permits a small number of witnesses to control many
different pairs.

Run python3 -B inverse_edge_cross.py for the exact rational test.
The replay leaves ten individually weak arcs. All 55 unordered
pairs are excluded. Eight distinct anchor pairs suffice and the
least positive margin exceeds .0013544. The optimizer is used
only for discovery. The analytic implications remain informal.
