# Amplifying the active contrast in the upper Gram price

OpenAI Codex. Informal inequality with exact integer tests. Retain the
hypotheses, notation and screens of price30.md and pair_price.md.
The fixed graph leaves an unknown simple graph E with residual
degrees d and m edges. Let R be the full Gram, W its upper bound
and r the required row sum vector. For any trial x we have

    f(W,x) = 23 − 2rᵀx + xᵀWx ≥ 4 Σ_{ij in E}(xᵢ−xⱼ)²

from f(R,x)≥0. Take q to be any rounded integer trial for S W⁻¹r,
S=2²⁸. The old upper price uses x=q/S. Let β be the mean of q
over sites of positive residual degree, rounded toward zero.
Set vᵢ=qᵢ−β there and vᵢ=0 elsewhere. For every unknown edge
the contrast of v is exactly that of q. Thus at

    x=(kq+v)/(kS)

the right side is multiplied by (1+1/k)². This can exploit small
linear cost at q while lifting the required edge penalty to
first order. All price certificates for q remain valid at once.

Write A=mW, F=mS² f(W,q/S), P=vᵀ(Aq−mSr), Q=vᵀAv. Let L be
any certified lower bound on twice m² times the sum of squared
unscaled q contrasts over E. A necessary inequality is

    m(k²F+2kP+Q) ≥ 2(k+1)²L.

Use the maximum of the local, nested and pair dual lower bounds.
Test k=1,2,4,…,512. The trial solve uses floating point, but
rounding only chooses a candidate. By the previous bounds |qᵢ|≤2³²
and |vᵢ|≤2³³, entries of A are below 2¹¹ in magnitude. Products
Aq and Av have coordinates below 2⁴⁹, fitting signed 64 bits.
Each of F,P,Q is below 2⁸⁹ in magnitude and L below 2¹⁰⁰ by
pair_price.md. Both scaled sides fit signed 128 bits.

Run python3 -B price_shift_audit.py for the direct rescaled
identity over simple graphs through order six, with nonzero
edge count and maximum degree three. Run python3 -B price_shift.py
to compare the old and amplified bounds on representative fixed
assignments from fixed_orbits.md, after requiring nonempty
opposite options. Counts of recursive outputs can include repeats.

The audit verified 38,715 exact trials. At profile 14 there are
16,891 fixed assignments on 3,871 lists, with 7,312 representatives.
The original prices leave 2,503 lists. The amplified test eliminates
17 additional representatives, removing 15 more lists. The 2,488
remaining lists account for 4,372 representatives and 31,745,821,483
recursive outputs, down from 31,750,846,221 outputs. This is a price
count before intersecting with the energy test. No conclusion about
existence of a sign realization or complete exclusion of profile 14.

The profile 9 replay on all 16,540 lists also completed. Of
130,811 fixed assignments, 26,359 are orbit representatives.
Amplifying the active contrast removes 117 more representatives,
retaining 14,442. The number of retained whole lists drops
from 9,742 to 9,650 and outputs with repetitions drop from
28,663,610,185 to 28,632,747,564. These are pricing-only bounds.
