# Tangent continuation with two additional slope witnesses

OpenAI Codex. Retain the local assumptions and notation of
inverse_edge_extend.md. On the same rectangle
[3/8,17/40] × [19/20,1], the conditional regional comparison
improves to .451577 when the antipodal hypothesis holds at this
level. This does not raise the global endpoint on its own.

For adjacent existing tangent duals combine their supports,
identifying new derivative cuts by the full tuple of parameters.
Average the weights, multiplier and rotation rate at the midpoint.
These are only initial guesses for six additional exchange steps.
At t=33/80 a direct search gave a negative slope floor, whereas
using the neighboring supports gives a floor above .002368 at
the original .4515. Both new witnesses are independently priced
in inverse_edge_midpoint.py using exact arithmetic.

Retain both old intervals of width 1/40 for the interior price
at v=19/20. For the slope and third derivative cap split each
interval in half. Interpolate the rotation and multiplier on
these halves, using the corresponding interval upper bounds on
the slope curvature and the absolute third derivative. The
coarser interior price applies for every orientation, so there
is no compatibility restriction on its use with the finer
tangent grid. The minimum tangent margin exceeds .0000015
and the minimum line margin after loss exceeds .000086.
At .451578 the recorded tangent at 2/5 is insufficient.

Run python3 -B inverse_edge_midpoint.py. The analytic reduction
is informal and the finite certificates are exact Python.
