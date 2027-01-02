# Interior replay for the third height comparison

OpenAI Codex. Use the 991 prices obtained after inverse_edge_ten.py
clears the last ten cells. These remain lower bounds on the
large-antipodal branch with split .4518085728 because every
antipodal price previously substituted was at most that split.
The bridge estimates do not depend on the level being tested.

Recompare all 828 interior cells at .451805 using their ordinary
and angular lower bounds. On the recovered rational price table
the residual count is zero. Combine with the shifted branch, band
and 32 outer rectangles of inverse_edge_peak.md.

The component checks give a conditional .451805 comparison.
Run python3 -B inverse_edge_five.py for a combined replay from
the original inputs. The analytic reductions remain informal.

The same interior computation continues beyond the joint goal.
In order, raise the target to .45183, .4519 and .452. Recompare
all 828 cells at each step. The respective residual counts are
4, 15, 13. At each level one additional bridge sweep in sorted
corner order clears the residuals. Earlier prices never decrease.
The .452 comparison is restricted to the interior.
