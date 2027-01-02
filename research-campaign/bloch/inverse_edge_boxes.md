# Tracking a minimizing direction through a pair of arcs

OpenAI Codex. Refine the informal argument of inverse_edge_pair.md.
Let T be the target, including the same offset in every test.
Suppose both reflected problems fail and take one global minimizer
of each. Both belong to arcs failing the ordinary endpoint test.
Interchanging f and its conjugate if necessary puts the two arcs
in increasing index order, with equality allowed.

Write C and W for the support bound and the angular width upper
bound of the first arc. The first minimizing point is at distance
d from the left endpoint. For d in [x,y] inside [0,W] the distances
to the endpoints are at most y and W−x. At a distance z≤W<1 from
the minimizing point, variation of constants gives a strict upper
bound on the projection of

    U(z) = T + (C−T)(z²/2−z⁴/24+z⁶/720).

Indeed the homogeneous part is the minimum times cos(z), the
derivative term vanishes and the integral is bounded by C times
1−cos(z). The displayed polynomial is increasing on [0,1] by
differentiation, and the Taylor alternating bound applies there.
Consequently u=U(y) and v=U(W−x) bound the two first projections
strictly from above. Discard this interval if either is at most
its respective individual lower price.

For each endpoint k of the opposite arc, let J₀ and J₁ be the
joint lower prices pairing k with the left and right endpoints
of the first arc. Include the corresponding vertical corrections.
The second projection at k is bounded below by

    max(B_k, J₀−u, J₁−v).

Apply the ordinary unequal-endpoint test to the second arc using
these two increased prices. Success excludes simultaneous failure
for d in the whole interval. Otherwise bisect [x,y] into closed
halves, keeping the same second arc. A valid certificate requires
both halves to pass before the depth limit. Thus only one variable
needs a subdivision even when both directions are unknown.

At T=.452085 and offset .0160686301, four weak arcs require ten
unordered pairs. Exact Python passes all ten with 42 terminal
intervals in total. At .45209 the same offset and depth 12 leave
the pairs starting at (124,269), (127,490), (269,269) and
(490,490) unresolved. The shifted comparison is conditional on
the prior analytic estimates. Run python3 -B inverse_edge_boxes.py.
