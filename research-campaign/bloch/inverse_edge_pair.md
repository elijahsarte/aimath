# Combining failures on two reflected source circles

OpenAI Codex. Informal lemma for the small-antipodal case. Work
after rotation to an antipodal minimum at 1. Test the upper shifted
circle on f and on g(z)=conjugate(f(conjugate(z))). Both maps
have the same antipodal value at 1 and zero angular derivative
there. A successful test on g gives the required disk for f by
conjugating the source and the target. The two tests use the same
arc grid, support caps and vertical offset.

At endpoint j let B_j denote the existing uniform lower price
including the vertical correction. Use a target T below every
support cap. On each closed arc between j and j+1 choose h≥0
such that the unequal-endpoint test passes with B_j+h and
B_{j+1}+h. Choose zero whenever the original test passes. If a
global minimum below T lies on this arc, its endpoints cannot
both meet these increased prices. This follows by the same
variation-of-constants argument, applied to their actual values.
Hence a minimum below T yields an endpoint j of a failing arc
where the actual price is strictly below B_j+H_j, with H_j
the largest h among the adjacent failing arcs.

Suppose the following joint price bound holds for all j,k among
endpoints incident to failing arcs, allowing j=k.

    price_j(f) + price_k(g) ≥ B_j + H_j + B_k + H_k.

Then simultaneous failure is impossible. It suffices to check
unordered pairs since interchanging f and g preserves the class.
The two vertical corrections cancel against those included in
the original prices, leaving only the raw lower prices and gains.

## A joint residual penalty

Use each endpoint's dual constraints from inverse_stationary.md.
For a mirrored record the input function changes to
−conjugate(f(−conjugate(z))), so the coefficient a_n of z^n
in its derivative changes to (−1)^n conjugate(a_n). In a real
linear expression Re(r_n a_n) the residual coefficient therefore
changes to (−1)^n conjugate(r_n). The second endpoint incurs
one further conjugation because its function is g.

Add the two objective constants and subtract both sample charges,
tail bounds and antipodal adjustments. Before applying the single
coefficient penalty from ellipsoid50.py add the first transformed
complex residual to the conjugate of the second. The coefficient
sequence is now that of one normalized map f. Sum both residual
rounding budgets at each degree and round the joint Euclidean
norm upwards. This gives a valid lower bound by the same coefficient
boxes and Parseval estimate as each individual calculation. A
strict decrease of the penalty can pay for the two gains H_j,H_k.

This lemma requires no assumption on how the two minimizing
directions are coupled. The test can be stronger than the original
one only when the transformed dual residuals exhibit cancellation.

## A working pair test

At T=.452075 and offset .0160486301 use the same 38 arcs and
dual rows as inverse_edge_reprice.md. For each failing interval
search for a passing common increment h on the grid of step
10^(-10). Recheck the resulting increment directly. Seven endpoints
occur. The 28 unordered pairs, including the diagonal, all have
strict surplus greater than .00000461 after both increments.
The smallest surplus occurs at grid positions 124 and 269 and
their reflections. With the same offset, raising T to .45208
fails this sufficient test on that pair.

Run python3 -B inverse_edge_pair.py to reproduce the exact
shifted comparison. The argument selecting one of the two
source circles is informal. The angular comparison is separate.
