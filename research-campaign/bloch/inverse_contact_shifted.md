# Extending the joint support grid towards smaller angles

OpenAI Codex. Informal comparison with the hypotheses and
the method of inverse_contact_coupled.md. Keep the integral
weights 5 and 7, the support reference .44735 and the
condition (λ−1)G²≤2 on every row. Shift the first angle
from .084949 to .076962 and reoptimize the prices at the
other angles. The rows in inverse_contact_shifted.py give
these rational upper bounds for the same functional.

| Angle t | d | Upper bound P |
|---:|---:|---:|
| .076962 | 77 | 22.291226949401 |
| .080956 | 81 | 22.136639620133 |
| .084949 | 85 | 21.978963993021 |
| .088941 | 89 | 21.802711570550 |
| .092933 | 93 | 21.637112079031 |
| .096924 | 97 | 21.514634207421 |
| .100914 | 101 | 21.401740214290 |
| .104904 | 105 | 21.223675273504 |

Each row contains 42 complex supports and the four
multipliers, at scale 10⁹. The numerical search only gave
proposals. The weighted residuals, support costs, tail,
interpolation errors and maximum price tests use rational
arithmetic as in inverse_contact_coupled.py.

Each bound is (floor(10^12 P) + 1) / 10^12 for the rational
result P returned by support. At .45275248 this reduces the
coupled leaf count from 1534 to 1047.

Run python3 -B inverse_contact_shifted.py for reconstruction.
The exact eastern component on the previously validated input
recomputed eight prices, transferred and joint prices and the
partition at .45275249. This uses 46 ordinary, 36 midpoint, 36 earlier
integrated, three second-arc and 2918 coupled leaves. At .4527525
a depth-42 box survives near (.389829,.991857). The global .45275249
comparison retains the assumptions and earlier western,
interior, shifted and Hermite tests. No Lean promotion.

## Local comparison at .4527525

On [.389789,.389869] × [.991817,.991897] the 16 by 16 equal
subrectangles pass the coupled test using only the .084949 and
.088941 nodes. Each test checks containment of the entire angular
interval before using that segment's step and multiplier variation.
For r = d/2000 the alternating sums through degrees seven and nine
enclose 2 atan(r) after doubling. The larger endpoint error over
both nodes is below 323/10^9. Use the exact rational enclosure
error in both the slope and quadratic terms. This checks a
neighborhood of the reported surviving box under the same
hypotheses.

## Full eastern comparison at .4527525

For each eligible box retain both endpoints of every grid segment
intersecting its closed angular enclosure. These segments are consecutive,
so restriction preserves the interpolant wherever the enclosure is
covered. The containment test rejects any extrapolation. Bound the
angle error and multiplier variation on this restricted grid, falling
back to the full grid if needed. At depth limit 42 the exact rational
cover returns (46, 37, 35, 0, 3, 4604, None), with no unresolved box.
This improves the conditional eastern comparison by 1/100000000.
It does not establish an unconditional Bloch bound.
