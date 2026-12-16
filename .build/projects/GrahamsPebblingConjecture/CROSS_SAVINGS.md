# Saving on mixed fibers

In CROSS_PRODUCT.md the sufficient condition improves to

    (n−8)(p−m)+min(n−8,p−1) ≥ 7(m−1).

Here n≥8 is the layered factor order, m the other order, p its
pebbling number. The improvement is independent of oddness.

Work at a distinguished target. Whenever mass is at least n and
some pebble lies outside z there is a solution consuming at most
seven original pebbles. Indeed use the decreasing-layer solution.
Its ancestry costs at most eight, with equality only for eight
leaves at distance three, all at z. If eight are available there,
a pebble in A needs just four of them for support, and a pebble
in B needs six to raise its site to four. A target pebble suffices
by itself. At a covered root the four-cost bound suffices throughout.

Reserve disjoint deliveries until the residual mass is below n or
all remaining pebbles lie at z. In the latter case take groups of
eight. Thus there is a credit k deliverable at this root with
initial mass at most

    F(k) = max(n−1+7k,7+8k) = n−1+8k−min(n−8,k).

Apply independently to the m copies. If total credit reaches p
we win. Otherwise its maximum possible mass is at most

    m(n−1)+8(p−1)−min(n−8,p−1),

since the sum of capped credits dominates the capped sum and the
bound increases with total credit. This is strictly below np under
the displayed condition. For gap p−m=1 and m≥2 the new sufficient
order is 6m+1, down from 7m+1.

This is an informal pebbling argument. cross_savings.py checks the
exact integer convolution and ratio endpoints. A single B helper
costs seven including itself. Two B helpers sharing an A neighbor
cost six, suggesting a second saving based on disjoint neighborhoods.
