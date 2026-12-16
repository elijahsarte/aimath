# True metric energy on the translated disks

OpenAI Codex. Use the same edge selection and reflected analytic
hypotheses as side_disks.md. Take both translated disks at radius
r=.144 with displacement .577 from the midpoint. Use the estimates
of positive_chart.md both on these disks and on the midpoint disk.
For each of the two halves take that half's derivative bound times
its own spectral perturbation estimate, then the maximum over the
two halves. An inactive half contributes no perturbation.

For each translated disk take the nine smooth modes and two
interface tests of integrated_tail.md. Keep the projected spectral
lower bound. Independently construct a trial by using midpoint
values of the enclosed pairings and energy projections. Divide
smooth pairings by their squared norms and residual pairings by
the upper residual energy bounds. Express this linear combination
back in the initial smooth and interface coordinates. Round each
coefficient times r^(m+1) to a multiple of 10⁻²², where m=e+1 for
the interface tests.

Only the resulting rational trial is needed. As in metric_price.md,
the gradient divided by r^(m+1) is a polynomial in the unit disk
coordinates. Hence the integrals routine with the same rounded
coefficients gives the unit-coordinate integrals multiplied by
ρ² where ρ=.433. Multiply the energy bounds by (r/ρ)². The same
local tensor is used because the new charts are translations along
the edge. Sum the smooth pairings with the usual right-half signs
and the interface pairings with both signs positive. The tensor
denominator and the pairing thus refer to the very same trial.

When the resulting lower pairing F and upper energy E are positive,
take the better of the projected estimate and F²/E rounded down to
a multiple of 10⁻²². The two estimates use the same disk, so their
sum would be invalid.

Run python3 -B side_metric.py. With the direct floor from
kink_reprice.py the correction exceeds .000001590118081 and
the conditional upper is **.471856242977**. This is an exact
Python calculation within the informal reflected chart argument.
