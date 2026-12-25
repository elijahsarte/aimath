# Exact budget for two large toggle blocks

Use the additive integer model of [ToggleBalance](ToggleBalance.md).
Write J = 2j. For C ≥ 2 and w,b ≥ 2C the least J before rounding is

    max((C−1)(w+b)−4C+2, (C+1)b−2C+C²−max(0,3C−w)).

The minimum integer j is half this maximum rounded up. This concerns
additive row feasibility only. Graph realizability remains open.

## Why two rows determine the threshold

Both pure blocks are eligible. A block of size n must have total at least
(C+1)n−2C. Adding these bounds and applying the full general row gives
the first term. Sort the inside block. Its largest C entries sum to
at least C²+min(C,w−2C) by the sorted split lemma with baseline C.
Take them together with all outside entries in the shore upper bound.
This gives the second term. Lean's necessary theorem takes these four
row inequalities and the ordered split as hypotheses.

Put 2C entries of weight C in each block and give the rest weight C+1.
If a,d entries include x,y lower weights, the deficit from constant C+1
is x+y. It is at most 2C+2ad, since for positive a we have y ≤ d
and otherwise x vanishes. This proves all lower bounds. For the general
upper bound the worst subset is the full set since each weight is ≥ 2.
For the shore bound include all outside entries and maximize

    (2C+1)a − a² − C − max(0,a−(w−2C)).

The quadratic gains 2(C−a) in one step while the penalty grows by
zero or one. Hence a = C maximizes it, even when w < 3C. The Lean
theorem sharp proves the equivalence for this assignment over all
admissible subset counts.

## Consequence when j = w+b

For w ≥ 9 and b ≥ 8 the additive cap is three exactly when w ≥ b+2,
and two otherwise. Indeed C = 2 always passes, C = 3 requires
4b+3 ≤ 2(w+b), and C = 4 would force w+b ≤ 14 by the general row.
For larger C the same general obstruction increases by w+b−4 per
step. This corollary follows on paper from the threshold.

## Reproduction

From the project directory with LEAN_PATH set to that directory run

    lean -o OverfullConjecture/ToggleBalance.olean OverfullConjecture/ToggleBalance.lean
    lean OverfullConjecture/ToggleThreshold.lean
    python -B toggle_threshold.py

The Python test covers 791 triples with C from 2 through 8, w from
2C through 4C+4 and b from 2C through 3C+1. It checks every row on
the explicit weights, finds their totals in the interval solver and
excludes all totals at the preceding j.
