# Two alternative routes suffice at eight holes

OpenAI Codex. Informal prism lemma under the odd test of four_packing.md.
For h=8, price ten suffices if every far source with a unique shortest
route x,g,e,r has two alternatives x,y,a,f,r with y far and a different
from g. Require distinct y, distinct a and distinct f within each pair.
One may have f=e.

Use eight_holes.md through the ordinary branch tests. The common far
vacancy argument needs only one other path per donor when three donors
touch the vacancy. If that path returns to the own exit, divert the
donor and retain two units at the old emitter as in four_packing.md.
Matching to Z empty multi-exit gateways now removes at most 2Z offers.
With the notation there we obtain

    E+H+Z+B+C ≤ 7,
    D+2C+2Z+2S+2H+4 ≤ 2E,
    2E ≤ 2H+S+2Z+D+B+EC.

A costly exit needs a gateway vacancy. Indeed with no prior output,
each initially occupied gateway has a single spare. Two touched
gateways give two outputs for eight. At one gateway three transfers
and its spare cost ten. Thus C positive implies E+H+B+C+1 ≤ 7.
TwoAtEight.lean now gives H=Z=S=0 and the following split.

## Two costly exits

E=4, B=D=0. Every donor must offer both costly exits. There is just
one hole left for a gateway. Both costly branches have d=2. Without
a prior output every single-exit gateway therefore has one unit after
direct receipts (R≤m and equality is required). Included multi-exit
gateways also have one unit, with Z=0. Two different touched gateways
thus give two outputs costing at most ten. All four proposals at each
exit must use the sole initially vacant gateway. This contradicts
distinct gateways within a donor's pair.

## No costly exits

B≥4 and E+B≥6. Pick any B branch. Its one offer cannot be at a
multi-exit gateway. Such a gateway has a unit and its emission would
combine with the prior output guaranteed by d=0 and the empty exit.
A frozen emitter of stock three would solve outright. After the offer
failure forces b=J=0 and R=m+1 before the offer, with augmented stock
three at one gateway and one elsewhere, by the tight count in
branch_growth.md. Choose an original local receipt w at that emitter.
It exists since at least two receipts were needed. It has unique
shortest route, since redirecting it leaves two units there and
produces a second output for total price at most nine.

The source of w cannot be adjacent to or share an occupied far
neighbor with any exceptional donor. Send w via that donor to its
original emitter for at most four plus six, using only original
receipts. Hence the two alternatives of w can each be tested
independently alongside any one original offer, with no spare conflict.
Neither can reach an exceptional exit, by the original emitter test.
Neither can reach any B exit. Use that branch's original offer as
well. For a return to its own branch divert w, leaving two units,
and use the different gateway. For another branch add a fourth unit
to its emitter or produce a second emission. Multi-exit gateways
have at least one frozen unit. In all cases at most two transfers
and two direct units suffice, costing at most ten.

Each remaining alternative needs an initially vacant gateway or exit
since H=0. The two vacancies are distinct and outside the root and
the E+B exits. Only one hole remains, a contradiction.

Exact two_at_eight.py enumerates four numerical tuples and 28 reduced
four-offer patterns. Lean proves only the numerical split. The graph
argument and its dependencies remain informal.
