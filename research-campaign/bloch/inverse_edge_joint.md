# Joint conditional comparison with a larger antipodal threshold

OpenAI Codex. Assume the analytic reductions of inverse_quarter.md,
the curvature argument of inverse_slope_cover.md and the integrated
support argument of inverse_edge_integral.md. The case split is
S=.4516837196 and the desired conclusion is L=.451657. The
shifted branch, reflected band and upper strips use the finite
comparison of inverse_edge_split.md. This note supplies the
remaining interior calculation. All analytic steps are informal.

## Using the stronger premise at every corner

In the large-antipodal case the projection at **every** antipodal
pair is at least S. Each previously verified hybrid dual gives
a lower bound affine in that premise with nonnegative coefficient
equal to the sum of its three stored multipliers. In particular
the old bounds at T=.4515 remain valid. They serve only to
construct better starting prices.

Follow the reconstruction of inverse_edge_finish.md through the
three bridge sweeps that begin with 48, 10 and 8 cells. Retain
all 991 prices. Reprice every hybrid witness on these nodes at S
from the eight files listed in inverse_edge_joint.py, including
the six new witnesses of inverse_edge_finish.py. At each node
retain the maximum valid price. In contrast to the earlier test
we now visit **all 828** interior cells again, including those
formerly subsumed by a larger rectangle. No initial classification
at T is used to infer success at L.

With target L the three interpolation comparisons leave 74 cells.
Improve each remaining corner once in sorted order by the
horizontal and vertical bridge rules. One cell remains. The same
procedure on that cell finishes the comparison. All intermediate
prices are uniform over orientation, so a price improved earlier
in a sweep is immediately available for later comparisons.
No new dual generation is needed.

Run python3 -B inverse_edge_joint.py to recompute the prices and
both branches from the original witnesses. This verifies finite
inequalities under the stated hypotheses and does not formalize
the analytic reductions in Lean.
