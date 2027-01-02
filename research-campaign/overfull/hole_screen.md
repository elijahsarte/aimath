# A graph test for the forced endpoints

OpenAI Codex. Informal necessary condition under the hypotheses of
star_budget.md for r≥2. All vertices and edges in this test come
from the original uncolored graph. Put

    h = deg_S(u)+deg_S(v)−k,
    d(x) = k−deg_{G[S]}(x)−1_{xu present}−1_{xv present}.

Use only x in S adjacent to u or v. Split them into common, u-only
and v-only lists C,L,R, each sorted by decreasing d. For a list A
let tail(A,i) be the sum after dropping the first i entries, zero if
the list is exhausted. Necessarily

    min_{0≤i≤min(h,|C|)}
      tail(C,i)+tail(L,h−i)+tail(R,h−i) ≤ h.

Indeed each interior vertex has exactly k−deg_{G[S]}(x) missing
colors. Each crossing to u or v accounts for a different missing
color there. The ordinary colors have no other holes. Each mobile
exceptional color has two further holes, both outside the endpoints
of X and Y by port_orbit.md. Each frozen color has just one further
hole. Therefore the sum of d on the endpoints of X and Y together
(count each vertex only once) is at most h. This counts unused
holes as well as actual crossings to the other exterior vertices.

To minimize the sum under arbitrary deletion of up to h incidences
on either side, removing a common vertex costs one deletion on each
side. For fixed i common vertices removed, discard the i highest
weights there and the h−i highest on each separate list. Partial
deletions at common vertices give no benefit. This proves the
displayed minimum for the relaxation. The true deletions are more
restricted. For h=1 take i=0 only, since the same frozen color
cannot occur twice at a common vertex. For h=0 every vertex in
the three lists is saturated and has no other exterior neighbor.

A second necessary condition is that at each common vertex d≤j
and at each vertex with d>h every incident edge to u,v must be
frozen. Hence common vertices with d>h require h≥2. The relaxed
test discards these restrictions. For example with h=1 and one
common weight two, deleting that vertex in the relaxed test loses
all its weight but is impossible with real colors.

python3 -B hole_screen.py compares the minimum with brute incidence
deletion on 13,104 small profiles. This finite check is independent
of the informal forced-path argument. The resulting test does not
exclude every star.
