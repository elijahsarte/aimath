# Odd-shore holes and the three-toggle boundary

OpenAI Codex. Informal consequences of the critical-star setting in
center_shore.md and port_orbit.md. Let C be the center cut size and
assume at least three relevant toggles. For the odd shore W write

    δ = k(|W|−1)/2 − e(W).

The no-overfull condition gives δ≥0. For each color i let w_i
count its interior S holes in W, and l_i count the unmatched
vertices of its matching restricted to W. Then l_i≥w_i, l_i is
positive and odd, and

    Σ l_i = k+2δ,    Σ w_i = D(W) = k+2δ−C.

If x counts positions of X on W, the ordinary holes on W number
at most x+V. The exceptional holes number at most j+2δ because
every ordinary label uses at least one local hole. Thus

    x ≥ k−C−V−j ≥ 2j−2 ≥ j−h.

The bound uses C≤2j+7, V≤j, and k≥6j+5. The port orbit
can therefore move every mobile label to an anchor in W at
once, preserving its two extra holes. In that coloring, every
mobile pair touching W gives at least two holes of its color
in W. Each frozen color with at least two holes in W also
uses at least three local holes by oddness, with distinct
colors charging distinct units of δ.

If W contains n mobile extras, s mobile pairs cross the center,
and f frozen colors have two or more holes on W, this gives

    (n+s)/2 + f ≤ δ.

Conversely this is exactly the maximized parity condition for
the center in orbit_cut.md with the degree identity imposed.
For any placement, a color's hole count plus its minimum crossing
parity is the smallest positive odd integer at least its hole
count. All mobile pairs meeting W attain a charge simultaneously
when their anchors are in W. This gives a direct split cap
`s≤2(δ−f)−n` for the center circulation in star_cuts.md. In a
tight odd shore there are no mobile extras, and each color has
exactly one unmatched vertex in the restricted matching. The
original edges crossing the center therefore have distinct
colors, and a crossing color has no interior S hole on W.

## Sharper boundary from mobile-hole avoidance

Select any three of the toggled vertices and call their set A.
The same sum as in toggle_center.md gives

    3(C+1) ≤ D(A)+2C+4.

There are at most six heavy incidences on A. If h≥2 then
`D(A)≤6+2j−h≤2j+4`. If h=1 and at most five heavy
incidences occur, the same upper bound follows. With six
heavy incidences, each row has both hub edges, at least one
nonfrozen, so A can carry only the single frozen extra hole.
If h=0 and at most four heavy incidences occur, use the full
2j extra-hole budget. With more than four, every row has a
heavy incidence, so avoidance again gives no extra holes.
Thus always `C≤2j+5`.

Equality requires all intermediate bounds to be tight.
For h=0, four heavy ports would leave at most one row for
2j extra holes, but a row has at most j. For h=1, five
heavy ports give two common rows, each forbidden to mobile
extras. The single other row cannot carry both holes of any
mobile pair. Thus equality requires h=2 and six heavy
incidences on A. Both extra holes of a mobile pair must be
on rows whose two hub ports are frozen. The four available
frozen ports force exactly two such rows. All mobile pairs
use those same rows, and the two frozen extra holes are
on the third. Consequently the three deficiencies are
`j,j,4`, and equality in the vertex toggle inequalities
`D(v)+2q_v=C+1` forces even j≥4.

In the equality case there are exactly three relevant toggles.
Every triple would have to contain the three vertices that
carry all the extra holes, so a fourth is impossible. For a
tight odd clique shore of size k, equality is also impossible.
All three toggles lie outside the clique, whose vertices
satisfy `D(v)+q_v=1`. The equality count requires two
crossing edges with both endpoints in A.

## A k-vertex odd shore forces a smaller center cut

Suppose the odd shore W has exactly k vertices, and put R=S\W.
Choose three relevant toggles A and set `a=|A∩W|`. Write m for
the number of missing edges of the clique on W. For v in W,
write m_v for the number of those missing edges incident to v.
Simplicity and the center degree identity give

    D(v)+q_v=1+m_v,    2m=2j+C−D(R).

The second identity uses `D(W)+C=k+2m` and `D(S)=k+2j`.
In the sum of m_v over A∩W, only missing edges with both
endpoints in A∩W can be counted twice. Using the individual
toggle inequalities gives

    D(A∩W)+a(C−1) ≤ 2 Σ_{v∈A∩W} m_v ≤ 2m+a(a−1).

Since `D(A∩R)≤D(R)`, it follows that

    D(A) ≤ 2j−(a−1)C+a².

There are at most `a(3−a)` crossing edges with both endpoints
in A. Summing the toggle inequalities also gives

    D(A) ≥ C+3−2a(3−a).

For a=1 this yields `C≤2j+2`. For a=2 it gives `C≤j+2`, and
for a=3 it gives `3C≤2j+6`. If a=0, the lower bound is C+3,
and the general deficiency bound `D(A)≤2j+4` gives `C≤2j+1`.
Thus `C≤2j+2` for any k-vertex odd shore, regardless of its
deficit. For a tight clique shore m=0, the same argument gives
`C≤2j+1` since all toggles lie outside W whenever C≥2.

At C=2j+2, every triple of relevant toggles has exactly one
vertex v in W. Both edges from v to the two toggles in R cross
the center, and every crossing edge meets A. Equality in the
upper bound forces every missing edge of W to meet v, and every
deficient vertex of R to lie in A. Each toggle attains
`D(u)+2q_u=C+1`, so the three deficiencies are positive odd
integers summing to 2j+1. A fourth toggle in W is excluded by
the triple count. A fourth toggle in R would have positive
deficiency by applying the same equality argument to a triple
containing it, contrary to `D(R)=D(A∩R)` for the first triple.
In particular, a center for a family of at least five relevant
cuts with a k-vertex odd shore has `C≤2j+1`, since its family
has at least four toggles by toggle_center.md.

`odd_shore.py` replays the parity identity by exhaustive
placements on small profiles. It also checks relaxed integer
three-toggle budgets for j through 35. These are exact finite
checks of count profiles. No new Lean claim is made here.
