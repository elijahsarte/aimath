# A smaller exterior and forced alternating paths

Assume the edge-minimal obstruction of critical_tips.md and absorb_star.md
with at least two edges in the exterior star. Let u be its center, v
the other endpoint of the heavy pair, r the number of edges, s the
number of isolated exterior vertices, and h the number of exceptional
colors used at both u,v. Write U,V for their respective ordinary port
counts in the balanced coloring minimizing the sum of squares.

Every exceptional color occurs at u. In fact, adjacency at an extra
leaf forces at least k−j saturated neighbors in the interior, so
U≥k−2j and V≤j. If an exceptional E misses u, exchange with an
ordinary at u as in port_exchange.md. There are more than three
distinct interior endpoints to choose from and U>V+1, so the sum of
squares strictly decreases even if another tip receives the freed
ordinary color. This proves the assertion.

Consequently a=k−deg_S(u)=V satisfies r≤a≤j. Each of the other r−1
leaves has at least a crossings by adjacency, since u has no saturated
exterior neighbor. Each isolated tip costs at least two crossings.
The heavy pair costs exactly k+h. Thus

    r(r−1)+h+2s ≤ (r−1)a+h+2s ≤ 2j.

In particular t≤j+2, or t≤j+1 if r≥3. In the single-edge case the
same t≤j+2 follows just by counting the isolated tips.

## Forced endpoints

Take any exceptional E missing v externally and any ordinary F used at
v. There are j−h choices of E and a choices of F. In the two-color
interior, the unique F hole y must be paired to the E hole carrying
the crossing to u. A common hole is counted as a path of length zero.

Indeed follow the alternating path from y to its E hole z. Interchange
the interior colors on that path, change the crossing yv to E, and
change the E crossing at z, if any, to F. This preserves propriety and
interior sizes, including when y=z. If the displaced crossing does
not lead to u then F is free at both u,v. Color uv with F and color
the other r−1 star edges with distinct remaining ordinary colors from
v. There are a−1≥r−1, and none occurs at u or any other leaf. This
contradicts noncolorability.

After that exchange in the forced case, E is now at v and absent at u,
with U+1 ordinary ports at u and V−1 at v. **Every** ordinary at u
in this new coloring must pair its hole to the E hole at v. Otherwise
exchange again at u with that ordinary. The ordinary counts become
U,V−1 and at most one new unit elsewhere. Their square sum is less
than U²+V² since V≥2, contradicting the original minimum. These path
constraints are simultaneous for all choices, but their incompatibility
has not been established.

The graph argument is informal. StarBudget.lean checks the initial
gap, strict square decrease and size inequalities under the numerical
hypotheses. star_budget.py checks extremal sizes through j=1000 and
the local completion rule through a=40.
