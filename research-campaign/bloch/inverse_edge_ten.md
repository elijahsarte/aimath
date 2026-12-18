# A final interpolation sweep at .4518

OpenAI Codex. The shifted, band and upper strip checks are
inverse_edge_heights.md at goal .4518 and split .4518079942.
On the complementary branch the antipodal comparison assumed
by inverse_edge_corner.md at split .4517912514 still holds,
so we may reuse its node bounds unchanged.

Revisit every one of the 828 interior cells. In an exploratory
exact replay from the recovered 991 prices, just ten fail the
higher target. Their weak corners have coordinates
(7/20,17/40), (63/160,23/80), (9/20,39/80), and (39/80,37/80).
The minimum was .4517830479. Use one sweep over the union of
the ten rectangles' corners, in increasing lexicographic order.
At each point keep the best existing value or either bridge
comparison along the two axes. All ten cells now pass, without
any new dual rows. Each interpolation uses only previously
established lower bounds, including earlier updates in this sweep.

The staged result relies on the recovered prices. For a fresh
reconstruction run python3 -B inverse_edge_ten.py. The added
return in inverse_edge_corner.interior exports the prices after
all its existing assertions, without loading an external cache.
This is conditional on the earlier analytic reductions.
