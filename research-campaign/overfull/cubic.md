# Balancing before splitting gives a cubic range

In the setting of fan.md with q=k−t≥2, the hypothesis

    k ≤ (q+1)(q²+2)

suffices for k-edge-colorability. The triangle and degree hypotheses
are retained. This is an informal theorem. CubicBudget.lean checks
the numerical estimates only.

Take a minimal obstruction and form the marked core A as in
detachment.md. Write a for the initial number of tips with at least
two ports, h for the final count in A, E for the excess, s for the
number saturated and r=t−h. Let b count singleton ports outside A.
As before s≥q+2 and

    2a+s(q−1)+E+b ≤ k,     h≤a+E.

CubicBudget.lean proves that these bounds imply

    r≥q(q+1),    k+b≤(q+1)r,    k≤2(q+r)(q+r+1),
    k(t+2)+h ≤ h²+2s(q+1)+2kr.

Fill the exterior to a clique except for the selected marked pairs.
These pairs are all internal to A. Degree bounds still hold, and
any two tips together have fewer than k ports since there are at
least four saturated exterior vertices carrying ports. Thus even
new triangles obey the bound.

Color the core (A and x) by the quadratic theorem in detachment.md
with parameter k−h=q+r. This appeal to an earlier theorem permits
new edges in the core. Balance the core color sizes as in puncture.md.
The number of core edges is at least h(h−1)/2+s(q+1), since the
core contains at least s(q+1)+E ports and lacks at most E clique
edges. By the last inequality the average color size is at least
(t+2−2r)/2. Its floor is at least ceil((h+1−r)/2) for both parities
of t. Therefore each color i occurs on at least this many core edges.

Assign r stubs at each tip in A and b at x using free colors, which
exist by the completed degree bound. Each core edge blocks two
distinct stub groups for its color. Thus each color load L_i is at
most h+1−2 ceil((h+1−r)/2) ≤ r. Also

    Σ(r−L_i)−r(r−1) = (q+1)r−b ≥ k.

This covers even the loss of one slot per color to parity. Allocate
loops and detach as before to reach the contradiction. The earlier
quadratic proof needed r≥h+1. Balancing removes that restriction.
The next barrier is the cost of moving every marked endpoint into A
when E is large.
