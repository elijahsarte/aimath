# Charging mixed tensor costs on individual tiles

In the tensor comparison of tensor_price.md use the same coefficients
on all strips, K=.500012 and h=.2501, with β=.7501. Take amplitudes in
millionths (3863,3777,1377,0,1983,3411,0). The derivative norm estimate
stays below .012. These coefficients suffice on a single strip, but
can fail when opposite shears coincide. Charge a separate additional
scalar e times the identity on each overlapping tile. For each possible
signed pattern p take a tentative e ≥ 0 by a numerical eigenvalue,
then certify the tensor inequality with that e by the exact determinant
and minor checks in Q(√3). If q is the sum of squared active shears,
the existing matrix routine can use K+e/q for this test. Set e=0 if
fewer than two active nonzero shears are present. Verify determinants
and circumradii for all 106 patterns, including all subpatterns.

Use the same incidence bounds and rounded keys as strip_weights.md.
For every key containing at least two labels, track each individual
face occurrence (counting the common start of the two rays once).
Check that there is at most one occurrence per direction and exactly
one per label in the key. Thus at most three occurrences share the key,
and at most one actual face there can involve multiple directions,
since two distinct overlaps would need disjoint sets of occurrences.
Possible rounding coincidences cause no problem. Use the largest fee
among all subpatterns of that key times the largest normalized Green
mass upper bound among its occurrences. For each such mass sum all
three oriented boundary integrals, by the same Simpson certificate as
strip_simpson.md with 256 subintervals per edge. Rotation preserves
these masses. This extra charge is valid regardless of which labels
actually meet.

The normalized total extra charge is below .000000157509. Subtracting
it from the unchanged additive tensor price evaluated at the new
amplitudes gives gain above .00000572559089. Run
`python3 -B research-campaign/bloch/local_price.py` for the arithmetic
including the signed strip bounds and full-strip mass checks for all
five active families. Under the informal reflected_bridge.md assumptions
this gives a conditional upper **.471858951782**. No new Lean claim.
