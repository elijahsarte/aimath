# A disjoint-arc criterion for polynomial lifts

OpenAI Codex. Informal extension of [strip_lift.md](strip_lift.md).
Let $F$ be analytic near a closed disk and let $f=F-a$ be
nonvanishing on its circle with $f'$ nonzero there. Suppose the
circle restriction of $|f|$ has finitely many nondegenerate
critical points with distinct critical values. Write $k$ for
the number of zeros inside with multiplicity.

For each level between the boundary minimum and maximum take
the connected open sublevel arcs $I$ on the positive circle.
Allow also the limiting arcs just before a merger, and just
before the final maximum. Exclude zero-length arcs at birth.
Write $\Delta(I)$ for the continuous increment of $\arg f$ along
$I$ divided by $2\pi$. Define
$$ b(I)=\max(0,1+\lfloor-\Delta(I)\rfloor),\qquad
 B=\max\sum_j b(I_j), $$
where the arcs are pairwise disjoint in their interiors and can
come from different levels. Thus an arc with strictly positive
net phase costs zero. This maximum exists since each arc contains
a minimum, and phase variation is bounded.

**Criterion.** If $k+B\le p$ then on the open disk $F=P(\phi)$
for a univalent $\phi$ and a polynomial of degree at most $p$.
No prior valence assumption is needed. With this condition on an
exhaustion of the unit disk, possibly with different centers, the
same conclusion and all the polynomial-lift rows of strip_lift.md
hold throughout the disk.

## Turn allocation

As the level increases, arcs are born at minima and merge in pairs
at every maximum except the last, where the final arc closes.
This is a finite binary tree. Each branch between such events
has cost the maximum of $b(I)$ along it, including its limiting
arc at death. Arcs on the same lineage are nested, and those
in incomparable branches have disjoint interiors. Thus $B$ is
the maximum total cost of an antichain. It is computed from the
leaves by the recursion
$$ d(v)=\max\{\mathrm{cost}(v),\ \sum_{u\text{ child of }v}d(u)\}. $$
Start with $p-k$ integer turns at the root. Give each child at
least its recursively computed demand and distribute any excess
arbitrarily. Each branch now has a nonnegative integer $q_v$
equal to the sum on its children, and
$$ \Delta(I)+q_v>0 $$
throughout. Conversely any allocation with positive widths must
have at least $B$ turns at the root, by summing over disjoint
branches. This gives an exact test for this strip construction.
It does not assert that failure rules out every polynomial lift.

## Gluing the strips

On each branch attach the strip from strip_lift.md with $q_v$
extra turns. Its phase width is $2\pi(\Delta(I)+q_v)$ at each
level. The orientation and matching of the two sides to the
source boundary are as in that note. At a minimum cap the bottom
edge by a disk of degree $q_v$ if positive, otherwise collapse
the zero-width edge. At a merger the increment on the new arc
is the sum of the two incident increments because the separating
gap has shrunk to a point. Thus the top edges of the two incoming
strips fit the bottom edge of the outgoing strip exactly. Translate
their angular coordinates by multiples of $2\pi$ so that they match
in the order of the arcs around the circle. Glue by these intervals.
The middle junction is identified with the maximum where the gap
closes. At the final maximum the width is $2\pi p$ since the total
increment is $k$. Attach the degree-$p$ outer cap as before.

For detail on topology, if there are $m$ minima and $c$ nontrivial
lower caps, there are $2m$ extrema plus two extra vertices at each
of the $m-1$ mergers, marking the two regular side points there.
There are $4m-2$ edges on the source circle, $2(m-1)$ horizontal
merger edges and $c+1$ cap edges. The faces are one source disk,
$2m-1$ strips and $c+1$ caps. This gives Euler characteristic two.
At the middle junction of a merger the link consists cyclically
of a source sector, an incoming corner, an outgoing half-disk
and the other incoming corner. At regular side subdivisions the
sectors also form a circle. The other links and all orientation
checks are as in strip_lift.md. The quotient is therefore a sphere.
Along an open merger edge the two polar charts extend across it.
At the finitely many vertices the same punctured-disk argument
gives power charts. In particular the construction does not require
phase monotonicity at an intermediate maximum. Uniformization and
normalization now give the criterion.

## Consequences and obstructions

Let $V_-$ be the integral of the negative part of the angular phase
derivative over the circle in turns. Each individual cost is at
most one plus that integral on its arc, so
$$ B\le m+\lfloor V_-\rfloor. $$
For example, $m\le p-k$ and $V_-<1$ suffice. If the phase is
strictly increasing then $B=0$ irrespective of $m$.

A failure of any row already established for polynomial lifts
would force a certificate of total cost at least $p-k+1$ on
every sufficiently large admissible circle, for every admissible
center there. Otherwise one could extract the requisite exhaustion.
This is only a necessary condition. General analytic functions
can have more than $p-1$ critical points inside and cannot all
satisfy this criterion.

Run python3 -B branch_lift.py for exhaustive small-tree comparisons
against disjoint antichains and the full topology counts.
No Lean certification.
