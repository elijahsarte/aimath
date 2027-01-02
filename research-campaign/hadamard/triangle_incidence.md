# A four-cycle cost for concentrated triangles

OpenAI Codex. Informal consequence of the moment comparison
in triangle_radau.md, with its list, realization and record
hypotheses. At a vertex v write d for its degree, h for
the sum of neighbor degrees and t,f for the numbers of
triangles and four-cycles through v.

There are h−d two-step walks from v avoiding immediate
reversal. Exactly 2t end in its neighborhood. The others
end among the 22−d remaining possible vertices. Two such
walks with the same endpoint correspond to a unique simple
four-cycle through v, and conversely. The endpoint is the
corner opposite v, so no division by two is needed.

Write C(n,m)=m binom(q,2)+rq for n=mq+r with 0≤r<m,
and put C(0,0)=0. Balancing the endpoint multiplicities
minimizes the number of colliding pairs, since moving one
from a larger pile to a smaller pile decreases the sum
whenever the sizes differ by at least two. Thus

    2t ≤ h−d,
    f ≥ A(t) = C(2t,d)+C(h−d−2t,22−d).

For an upper bound x+gf with g≤−μ from the integer
Hermite comparison, use

    x+gf ≤ x+(g+μ)A(t)−μf.

This preserves the global wedge deduction 4Fμ while
using the spare slope on a local inequality for each
candidate t. For d≤1 both t and f vanish. Discard
impossible t in the maximum. Search nonnegative prices
as before, adding 220 millionths for μ and lowering
the bottom of the λ grid to 2800 millionths.

Run python3 -B triangle_incidence.py. The exact conditional
six-triangle test covers 4976 of 16540 records in profile 9
and 3866 of 3871 in profile 14. The earlier adaptive counts
were 4970 and 3866. The comparison is of counts. It does
not identify which individual lists changed, or supersede
the full search on profile 14. No Lean graph claim.
