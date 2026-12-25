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
| .076962 | 77 | 22.2962 |
| .080956 | 81 | 22.1416 |
| .084949 | 85 | 21.9839 |
| .088941 | 89 | 21.8077 |
| .092933 | 93 | 21.6421 |
| .096924 | 97 | 21.5196 |
| .100914 | 101 | 21.4067 |
| .104904 | 105 | 21.2286 |

Each row contains 42 complex supports and the four
multipliers, at scale 10⁹. The numerical search only gave
proposals. The weighted residuals, support costs, tail,
interpolation errors and maximum price tests use rational
arithmetic as in inverse_contact_coupled.py.

Run python3 -B inverse_contact_shifted.py for reconstruction.
The exact eastern component on the previously validated input
recomputed eight prices, transferred and joint prices and the
partition at .45275245. This uses 46 ordinary, 17 midpoint, 29 earlier
integrated, three second-arc and 342 coupled leaves. At .4527525
a box survives near (.3899673,.9918606). The global .45275245
comparison retains the assumptions and earlier western,
interior, shifted and Hermite tests. No Lean promotion.
