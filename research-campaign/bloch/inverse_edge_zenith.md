# Ten panels above height 19/20

OpenAI Codex. Conditional angular component under the assumptions
of inverse_edge_focus.md and split S=.452085. For each of the five
intervals of width 1/40 from 3/10 to 17/40 retain the two base
height panels [19/20,39/40] and [39/40,1]. In the last two
intervals also cut the latter at 79/80.

Six existing rows of inverse_edge_focus.json and eight new rows
provide the prices at every required grid vertex below height one.
At height one apply the antipodal premise directly. Use the focused
multiplier rule and the exact solver-independent integer rounding
bounds from inverse_edge_focus.py. The eight hints originate from
the earlier two low rows at 19/20, three left rows at 39/40 and
three high rows at 79/80. As before, use two transverse bands and
a common velocity in each band across every height segment. The
extra cut at 79/80 changes the endpoint data, so one may choose
velocities independently on its two sides.

Exact replay of the ten minima in inverse_edge_zenith.py gives
a lower bound greater than .45207229. The weakest panel is
[2/5,17/40] × [39/40,1]. The earlier approach did not apply
focused prices at the intermediate height 79/80. This is a
conditional result for these ten panels only. Extending it to a
new global comparison requires all other panels and the 828-cell
interior to pass at the new level.
