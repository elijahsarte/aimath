# Checking every toggle subset with at most 30 comparisons

Fix a center cut of size C, j exceptional colors, w toggles in the
k-vertex odd shore W and b outside. Assume the counting bounds apply
to every subset with a inside and d outside, r = a+d ≥ 4. Its deficiency
D must satisfy

    (r−2)C + r − 2ad ≤ D ≤ min(2r+2j−2, 2j−(a−1)C+a²).

Subtract the lower bound from each upper bound to get the signed slacks
G and S (general and shore in Lean), including when a = 0. The test
checks only those comparisons. It does not impose nonnegative D,
consistency across subsets, or graph realizability.

Cover the domain by five integer rectangles [i,w] × [4−i,b] for
0 ≤ i ≤ 4, skipping empty rectangles. Every eligible pair is covered
by i = min(a,4). Both slacks are affine in d, so test d = 4−i,b.
For each endpoint G is affine in a and needs only a = i,w. For S,

    S(a+1,d) − S(a,d) = 2(a+d−C).

Clamp C−d to [i,w] to obtain a minimizing integer p. The Lean proof
factors the difference S(a,d)−S(p,d) as (a−p)(a+p−2(C−d)−1).
When a > p the integer step a ≥ p+1 absorbs the final minus one.
Conversely all tested points belong to the domain. The theorem
ToggleEnvelope.allSubsets states the equivalence over integers.

With j = 10 and w = b = 5 the four-toggle tests alone allow C = 9.
The full test gives C ≤ 5. At C = 6 the (5,0) subset has shore slack
20+25−5−7·6 = −2. At C = 5 all comparisons pass. Since r−2 and
r+a−3 are positive, binary search finds the exact scalar cap. The
initial upper bound uses ad ≤ 4 for r = 4.

Run `lean OverfullConjecture/ToggleEnvelope.lean` and
`python toggle_envelope.py` from the project directory. Python checks
the reduced test and its witnesses against direct division on every
subset for 2 ≤ j ≤ 35, 0 ≤ w,b ≤ 15 and 0 ≤ C ≤ j+7.
