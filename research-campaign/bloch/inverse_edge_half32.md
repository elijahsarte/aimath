# Split the lower outer panel into two equal parts

OpenAI Codex. Conditional on the analytic hypotheses in
inverse_edge_band32.md, keep the same split .4519689174. At
t=2/5 and 17/40 average the existing duals at v=9/10 and 19/20
to seed a six-round numerical exchange at 37/40. Retain the
positive weights and active extra constraints. Reprice these two
proposals at the split with the rational verifier.

Use the vertical velocity comparison on each half of the low
panel at these two t endpoints. Also apply it between 19/20
and 39/40 to the left neighbor, and split that same height
range at 77/80 on the right. Each of the subpanels can choose
its own velocity because each common edge has a bound uniform
over all orientations. Keep the best verified floor on each
entire rectangle after taking minima over its subdivisions.

The two new prices exceed .45221697 and .45220137 respectively.
These are checks of the angular comparison only. Run python3 -B
inverse_edge_half32.py for the full conditional comparison,
including the shifted branch and all 828 interior cells.

On the recovered rational table the exact outer minimum exceeds
.45194471569 on [2/5,17/40] × [19/20,39/40]. The preceding
lower panel now passes .45194549543.
