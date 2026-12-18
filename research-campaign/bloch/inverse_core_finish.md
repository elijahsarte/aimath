# Joint conditional comparison at .4505

OpenAI Codex. Keep the analytic hypotheses and reductions in
inverse_quarter.md. The shifted branch uses the 24-arc certificate
of inverse_renew.py repriced at .4505 and offset .018. In the
angular branch use inverse_angular_run.md on the two strips and
its reflected band comparison. The resulting 828 remaining cells
have v≤.9. All 991 initial node prices use either unconditional
projection duals or the trivial floor −1, valid by inverse_projection.
In particular this part of the calculation has no dependence on
the antipodal threshold.

At each rectangle take the maximum of the existing cell bound
and the two orders of recentered interpolation from
inverse_slope_cover.md. Use the higher cutoff .4515 as an early
exit for successful rectangles. On corners of the remaining cells
do two successive rounds of bridge interpolation along either axis.
An improvement can be used by another corner in the same round
since each bound holds uniformly in orientation. Keep all prices,
including those at nodes outside the remaining cells, for use as
bridge endpoints. This leaves 87 rectangles below .4515, of which
30 lie below .451 and only two below .4505. The last two are

    [19/40,39/80] × [41/80,21/40],
    [17/40,9/20] × [7/8,9/10].

For each of their corners use the better of its initial price and
the new hybrid price at .4505. The stored witnesses were proposed
using three exchange rounds at nominal level .4515. Both rectangles
then pass. The complete finite check is python3 -B inverse_core_finish.py.
It also checks the exact list of 30 cells needed for the next step.
All analytic deductions remain informal.
