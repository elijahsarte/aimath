# Two terminal disks per selected edge

OpenAI Codex. Keep the midpoint and translated supports of
side_metric.md. In each direction along the edge add another
disk of radius .048 centered at distance .769 from the midpoint.
The near endpoint of its diameter is .721, equal to the adjoining
disk's outer diameter endpoint.

Its center has distance at least √3/2−.769>.097 to either vertex,
so each half fits inside the corresponding triangle. For two such
centers on different edges the distance is at least .097 by the
formula (s−t)²+st for squared distance from side lengths s,t to a
common corner. For a terminal and a .144 center the two distances
from that corner differ by at least .192 and st is positive, giving
strict separation. The midpoint on any other edge is .75 from
this edge line. The line-clearance check of gap_disks.md already
ensures separation from all additional interior disks.

Use the same metric trial and projected tests as on the .144 disks.
In all midpoint and translated tests replace the majorant by the
residual of positive_residual.md. On the terminal disk the chart
radius bound rounds up to less than .959. In particular it is
below 103/104, so the nonincreasing derivative weights required
by positive_chart.md apply. The area integration of integrated_tail.md
depends on the actual offset and radius through the inequalities
for the updated chart bound. It applies also to these outer disks.
The gap test still uses its original (larger) global majorant.

## Pricing and normalization

Run python3 -B corner_disks.py, followed by python3 -B log_cap.py.
The terminal disks together with residual tail pricing raise the
full correction above .000001594628711. With the direct floor this
gives gain g>.000011470876517. Since the regular value calculation
in reflected_bridge.md gives log(α |H′(0)|)≥g, retain the positive
terms through order three in exp(g). The upper bound for the
normalized Bloch radius becomes

    .471861653452682 / (1+g+g²/2+g³/6) < .471856240817.

These are exact Python computations subject to the same informal
analytic hypotheses.
