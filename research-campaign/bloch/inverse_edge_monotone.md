# Monotone coupled disk supports on the limiting arcs

OpenAI Codex. Under the hypotheses of section_derivative_disk.md
we improve the shifted 24-arc comparison alone to .451634952.
Keep the original renewal witnesses. Instead of estimating the
support cap over narrow ordinate bins, differentiate its rational
expression with respect to the ordinate at fixed auxiliary radius.

For ordinate y and auxiliary radius b write B(y,b) for the final
completed-square expression of section_derivative_disk.md. Use
b=.881831 on arcs 6 and 7 and b=.834126 on arcs 14 and 23, using
zero-based indices in the 24-arc chain. The corresponding lower
bounds on ∂B/∂y over the full closed ordinate ranges exceed 3.48
and .86. These use exact interval arithmetic on the rational
expression with y′=1. All denominator signs and the positive
definiteness tests are checked on the full ranges. Thus in each
case B is bounded by its value at the larger endpoint ordinate.

The new caps are below 4.561503 and 2.397739 respectively.
The old curvature caps and widths are retained on all other arcs.
With offset .0175782548914 and antipodal threshold equal to target
.451634952 the shifted test succeeds, and reverting to the old
caps at this offset fails. The search for b was heuristic. Only
the stated rational parameters are used for verification.

Run python3 -B inverse_edge_monotone.py. The analytical deduction
is informal and the finite arithmetic exact. This replaces the
gate behind inverse_edge_offset.md, so its earlier exclusion still
applies to the earlier gate.
