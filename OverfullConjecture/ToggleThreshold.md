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

The Python test covers 1797 triples with C from 2 through 8. Both
sizes start at max(4,C), with w through 4C+4 and b through 3C+1.
It checks every row on the explicit weights, finds their totals in
the interval solver and excludes all totals at the preceding j.

## Extension to shorter blocks

For C >= 2 and w,b >= max(4,C), keep the general term and replace
the shore term by (C+1)b - 2C + C² - L(w,C), where

    L(n,k) = max(0, k + min(0,2C-n), 2k + 2C - 2n).

Balance the pure minimum (C+1)n - 2C. Measured from C+1, deficits
are zeros and 2C ones for a long block. For n < 2C there are
2C-n twos and 2n-2C ones. The smallest deficit on k entries is
L(n,k). Lean's realizes identifies every attainable deficit by
counting the larger entries in this deficit list.

For necessity, lowerBudget applies sorted compression at both
baselines C and C-1. The first controls the largest C weights for
w >= 2C and the second for w < 2C. Together with the outside
minimum this forces the revised shore term. The full row still
forces the general term.

For sufficiency, one block contributes at most 2C deficit and the
other at most twice its selected size, enough for the mixed lower
bound whenever both are present. Each weight is at least two, so
the full row maximizes the general requirement and all outside
entries maximize the shore requirement for fixed a. The remaining
expression is (2C+1)a - a² - C - L(w,a). Its quadratic part gains
at least two per step before C and at most zero thereafter, while
L gains between zero and two. Thus C is still a maximizer.
Lean's extendedSharp proves the resulting equivalence.

For example C=6, w=b=7 gives deficits five twos and two ones per
block. The general and shore terms are 48 and 63, so j=32.
