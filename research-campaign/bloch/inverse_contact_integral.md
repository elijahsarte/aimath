# Integrating the varying curvature estimate

OpenAI Codex. Under the assumptions of inverse_contact_crosscap.md,
use nine derivative supports, λ=2.104034 and the same Parseval
argument at ρ=.962242. The rational computation gives

    q″+q−λ(E−.477) < 2.021116247533 < C = 2.022.

Here E is the average of the projections in the two perpendicular
directions. This inequality holds pointwise without a condition
on E. We use the entire affine dependence along the middle arc.

Keep g,u,u′ and the midpoint orientation from the previous note.
Suppose m<L. Parameterize the middle arc linearly by s from zero
to one. If a,b bound the absolute cotangents of u,u′ respectively,
the middle angle has absolute value at most h=(1−s)a+sb.
The two perpendicular rays differ from the first and third
contacts by the middle angle plus or minus g. Their squared
displacements average at most g²+h². Thus

    E ≤ L+(B−L)(g²+h²)/2

by harmonic comparison at both contacts. Substitution of L for m
is justified by the small displacements established previously.

Let z=|u−u′|. Along this arc q″≤C+λ(E−.477)−m since q≥m.
Starting from the middle contact with derivative zero, integrate
twice with kernel z²(1−s). The mean of h² under 2(1−s) ds is

    a²/2 + ab/3 + b²/6.

Consequently the comparison from inverse_contact_crosscap.md
holds with 2.044 replaced by

    C+λ(L−.477+(B−L)(g²+a²/2+ab/3+b²/6)/2).

As before use the upper bound on tan g for g. This coefficient
is above L. Bounding z by |tan z| and then raising m to L in
the complete comparison is valid since both squared tangent
bounds divided by two are below one.

Run python3 -B inverse_contact_integral.py. On the previously
validated prices exact Python gives 61 ordinary and 27 integrated
leaves at .452728 in the east. With the .452758 interior and
western tests this yields conditional global .452728. A trial
at .452729 left a box near (.39087,.98275). This is an informal
analytic argument without Lean promotion.
