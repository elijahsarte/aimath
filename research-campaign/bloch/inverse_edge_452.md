# A conditional comparison at .452

OpenAI Codex. Use the antipodal split S=.4520671618 and the
analytic assumptions of inverse_edge_full32.md. The shifted side
passes S by the 38-arc comparison in inverse_edge_reprice.md.
On the other side the interior estimates of inverse_edge_five.md
remain valid. Each antipodal price substituted in obtaining the
interior estimates is at most S. Retain the .452 interior check,
including its last three bridge sweeps.

For the exterior repeat the band and 32 rectangle comparison of
inverse_edge_half32.md using S for every conditional dual price
and upper edge at height one. Use the interior prices for the
common edges before the last bridge sweeps. One rectangle remains
below .452, on [13/40,7/20] × [9/10,19/20].

Add four dual rows. Seed (13/40,19/20) from inverse_angular_run.json
and (13/40,9/10) from inverse_slope_finish.json. Use the ordinary
price record for (7/20,9/10) and inverse_strip_refine.json for
(2/5,19/20). At each position apply four rounds of exchange at
.4520197492 and retain the highest scoring row. Reprice these four
proposals with rational arithmetic at S. Use the unchanged prices
for the other corners on the remaining rectangle and on the one
over [3/8,2/5] at the same heights. Use the uniform velocity rule
of inverse_edge_band32.md on two transverse subintervals. Each
velocity bound still takes the maximum over four equal vertical
intervals.

The two resulting floors exceed .45222660 and .45202845. The
remaining minimum exceeds .45201011696 on the rectangle
[2/5,17/40] × [19/20,39/40]. These exact Python checks used the
recovered rational interior table. Run python3 -B inverse_edge_452.py
to reproduce the combined calculation from the original inputs.
The analytic implications remain informal.
