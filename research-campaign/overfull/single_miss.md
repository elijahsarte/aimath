# A fan centered at a marked zero

Under the same hypotheses and notation as zero_neighbors.md the
informal exterior theorem extends to

    k ≤ (q+1)(q²+3q−1).

The case s=q+2 was independent of k. Consider s=q+3. Each zero
misses at most one tip. At most one zero misses a saturated tip.
Indeed two such zeros would be adjacent. Start the fan at one
with the other as first leaf. In (1) of fan.md we may count only
saturated neighbors of the center, since all fan leaves are
neighbors. Thus h there is at most s−1, whereas the first leaf
misses q+3 colors after deleting the joining edge, impossible.

If all overloaded tips are saturated, at most one newly marked
vertex can therefore be zero. Distinct new positive marks each
cost a port in addition to the excess E. Hence

    k ≥ 2a+s(q−1)+E+b+(h−a)−1 ≥ 2h+s(q−1)+b−1,

where h again denotes core size. Thus r≥h+q+b since
s(q−1)≥2q+1. This gives r≥h+1 and (q+1)r≥k+b,
enough for unbalanced detachment.

Otherwise an unsaturated overloaded tip pays q+1 before its excess,
rather than the two counted for it in the original budget. The
extra q−1 gives r≥sq−q+b+q−1. If s≥q+4 the original
budget alone gives r≥sq−q+b. In either remaining case write
R=q²+3q−1. Then r≥R+b so (q+1)r≥k+b. Also

    (q+R)(q+R+1)+2(q+3)(q+1)−(q+1)R(q+3)
      = q³+3q²−q+9 > 0.

This implies the balanced inequality of cubic.md by monotonicity,
and k≤2(q+r)(q+r+1) follows from R≤q+r and q+1≤q+r+1.
Use balanced detachment. The range persists under deleting isolates.

This leaves the case of many zeros missing the same unsaturated
overload as the nearest budget obstruction. The calculation in
single_miss.py is an exact endpoint check, not a graph enumeration.
