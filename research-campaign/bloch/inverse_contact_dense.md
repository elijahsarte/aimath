# Nineteen derivative supports for the integrated middle arc

OpenAI Codex. In the conditional setting of inverse_contact_integral.md,
reprice the curvature functional using nineteen conjugate pairs.
Writing E for the average on the two perpendicular rays gives

    p″+p−3.132790 (E−.47) < 1.974250271361 < 1.975.

As in inverse_contact_crosscap.md subtract the conjugate supports
from the target coefficient vector and charge the second coefficient
separately. Use Parseval at .982 and the geometric second moment
tail from degree 240. The absolute target coefficient is at most
k R^k from this point since 3.132790 < k+1. The support proposals
came from repeated separation and descent. The integer rows in the
script are the only input to the exact upper bound.

Use this new affine inequality in the integrated comparison on the
rectangle of inverse_contact_wider.md, retaining its arctangent
bound. With the 29 prices of inverse_contact_joint.md at .4527462
the eastern rectangle passes on 44 ordinary and 45 integrated
leaves. A trial at .4527465 leaves a box near (.386915,.988717).
With the existing .452758 interior and western bounds and unchanged
shifted and Hermite band arguments the conditional global comparison
therefore rises to .4527462.

Run python3 -B inverse_contact_dense.py for reconstruction. Exact
component checks used the earlier validated tables, recomputing
the transfer and joint samples and the curvature certificate.
The analytic reduction remains informal, without Lean promotion.
