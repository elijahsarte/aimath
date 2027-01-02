# Extending the exchanged angular cover

OpenAI Codex. Use the shifted comparison of inverse_reflow.py
as detailed in inverse_scatter.md, together with the improved
single-anchor band of inverse_anchor.md.

At the trial threshold .4495 the 904 previous interior cells
outside the band leave successively 302,301,133,34,31 residuals.
The ordinary strip test leaves 13 intervals. The original exchange
rectangle in inverse_arc.json still applies to 14 of the 31 and
4 of the 13 at this threshold. The remaining interior cells all
lie in the union of

    [3/32,7/40] × [.95,1] and [3/10,3/8] × [.95,1].

The remaining strips lie in [21/80,3/8] × [.95,1]. Use exchange
on the same horizontal line v=.95, retaining the original three
exchanged duals and adding the five points t=j/40 for j=10 to 14.
Each new point uses two rounds of tangent additions. The same
rational interpolation comparison as inverse_arc now covers
[1/4,17/40] × [.95,1]. In particular this handles all residuals
except for the first small rectangle next to t=3/32.

Six further prices at j=3 through 8 give a second cover on
[3/40,1/5] × [.95,1]. The two verified ranges contain all
residual cells. Each exchanged price is used only on the line
v=.95 before the same moving-rotation interpolation, then vertical
interpolation to the antipodal hypothesis at v=1. The exact
certificate in inverse_subarc.json contains only the eleven new
prices, and is replayed by inverse_subarc.py. The two old
constraints on the strip at v=194999/200000 and the previous
band tests are kept separately in the earlier scripts.

Use python3 -B inverse_reflow.py and python3 -B inverse_closure.py
for the shifted and complementary comparisons. This is an informal
deduction of the joint conditional endpoint .4495 using exact
Python arithmetic. The analytic hypotheses and inverse branch
construction in inverse_disk.md still apply. No Lean certification
of this endpoint is claimed.

The direct replay in the recovered session also establishes the
intervening interval [1/5,1/4] at v≥.95. Thus the thirteen adjacent
intervals actually cover the single rectangle [3/40,17/40] × [.95,1].
