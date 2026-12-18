# Reconditioning on every possible edge

OpenAI Codex. Informal extension of price30.md using a necessary
test for each possible residual edge. Let F be the fixed simple
graph, d the remaining degrees and a the original degrees. For
each distinct i,j with positive demands and no fixed edge between
them, move ij to F, decrement both demands, and run pair_price.cpp
on this updated instance. A rejection forbids ij. If a vertex has
fewer allowed endpoints than demand, discard the instance. If an
active vertex has exactly its demand of allowed endpoints, condition
on all its allowed edges and repeat. Stop at one residual edge or
less. The rejections are necessary tests only.

## Why the earlier tests remain valid

New fixed edges can now connect two vertices of positive remaining
demand. The matrix comparison is unchanged. Write a for the
original degree vector of total sum 60 and m for the new positive
residual edge count. The difference between T of price30.md and
the unconditioned M of conditioned_gram.md has quadratic form

    4 Σ_{ij in F} (xᵢ+xⱼ)² + (4/m)(dᵀx)² − (4/30)(aᵀx)² ≥ 0.

This follows from Cauchy on the fixed edge sums together with m
copies of dᵀx/m, even on an infeasible branch. In particular both
new trial matrices remain positive definite, since W−T is also
positive semidefinite by the weighted variance inequality. Any
actual completion preserves aᵢ+dᵢ≤6 and the residual graph is
simple. The centered and difference price estimates apply directly.
The pair and nested bounds may allow residual use of a fixed edge,
which only enlarges the set of graphs they test. Thus all the
earlier integer comparisons remain necessary.

## Twin memoization

At each iteration group vertices whose transposition preserves the
fixed adjacency, remaining demand and right-hand side. The relation
is transitive since conjugating one such transposition by another
gives the third. All permutations inside each class are symmetries.
An unordered pair of distinct endpoints is equivalent to every
other with the same unordered pair of classes. Exclusion at one
representative transports to the entire pair of classes regardless
of the trial chosen by the floating solver. Rebuild classes after
any forced-edge update.

Run python3 -B price_condition_audit.py for a separate exact test.
The oracle minimizes the sum of squared color differences on
all nonempty subcubic graphs through order six for each labeled
degree vector. The C++ conditioning loop sees only the lower
bound from already fixed edge costs. It accepts all 2,038 optima
and excludes 379 positive-optimum instances one below. Run python3
-B price_condition.py for the actual profile 14 chain. No Lean claim.

The profile 14 replay eliminated 163 additional representatives
across 106 entire lists. The 3,933 remaining representatives
span 2,216 lists and 30,640,271,807 recursive outputs. Run python3
-B price_condition_cross.py for the energy comparison.

Exactly 95 of the 106 additional excluded lists passed energy.
The combined upper bound is 1,995 lists.
