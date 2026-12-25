# Additive toggle deficiencies

Use the bounds in [ToggleEnvelope.md](ToggleEnvelope.md) for every subset
of size at least four. Require D to be the sum of fixed nonnegative
integer weights on the selected toggles. This is a conditional counting
model. Applying it to a graph requires proving that the toggle contributions
are additive and the bounds hold simultaneously. No graph realization or
edge coloring follows from feasibility.

## A sharp family

Let w = b = m and j = 2m with m ≥ 7. The largest integer cut allowed
by this model is **2**, although all independent comparisons pass at 3.

* At C ≥ 3 each pure block has sum at least (m−2)C+m ≥ 4m−6.
  Take all outside toggles and the three largest inside. The shore upper
  bound is 4m−2C+9 ≤ 4m+3. Thus the largest three sum to at most 9.
  Every remaining inside entry is at most 3, giving total at most 3m,
  strictly below 4m−6. This obstruction also works for real weights.
* At C = 2 put four twos and m−4 threes on each side. With x and y
  selected twos the sum is 3(a+d)−x−y. The lower bound follows from
  x+y ≤ 4+2ad, the general upper from a+d ≤ 2m, and the shore upper
  from d ≤ m and (a−2)(a−3) ≥ 0.
* At C = 3 the general slack is 4m+4−2(a+d)+2ad. The shore slack
  is 4m+9+a²−7a+2ad−4d. For d ≤ 3 use a²−7a ≥ −12.
  For d ≥ 4 use 2ad ≥ 8a.

## Exact elimination of one block

For total nq+r with 0 ≤ r < n use r entries q+1 and the rest q.
The smallest and largest sums of k entries are respectively

    kq + max(0,r+k−n)    and    kq + min(k,r).

In any sorted assignment split into prefix and suffix, either the prefix
is bounded above entrywise by q or the suffix is bounded below by q+1.
Using the total in each case proves the balanced prefix sum is at least
the original one and the balanced suffix sum at most the original one.
Thus balancing each block preserves every lower and upper bound.

Enumerate the inside total up to the full-set upper bound. Subtract the
smallest inside sum from each lower bound and the largest from each upper
bound, leaving L and U for d outside picks. For d > 0 the possible
outside totals form the integer interval

    [L + (b−d) ceil(L/d), U + (b−d) floor(U/d)].

Necessity follows by bounding the omitted entries after taking the
smallest or largest d. For sufficiency, the lower endpoint is realized
by balancing L over d entries and appending copies of their ceiling
average. The upper endpoint works dually. Both are balanced, and each
extreme sum is nondecreasing in the total. Intersect all intervals with
the nonnegative full-set budget, checking L ≤ 0 ≤ U directly for d = 0.
The same balanced assignment then works for every row. To decrease a positive C by one, only
the a = 0 shore upper tightens. If b ≥ 4 and the full outside sum
equals 2j+C, decrease one positive outside entry by one. Nonnegativity
then bounds every pure outside subset by the new total. Otherwise no
change is needed. Every lower bound falls by at least two, proving
monotonicity for binary search (j ≥ 0).

## An integer obstruction

At j = 25, w = b = 7 and C = 5 the constant rational weight 32/7
passes every row by exact cross multiplication. Both pure sums must
be at least 32. The largest four inside plus all outside have sum at
most 51, so the largest four inside sum to at most 19. Each of the
remaining three is at most 4 by integrality. This gives at most 31
inside, a contradiction. The integer solver finds cap 4.

## Reproduction

Run `lean OverfullConjecture/ToggleBalance.lean` for the sorted split
lemmas, both obstructions, construction inequalities and scalar comparison.
Run `python -B toggle_balance.py` for the interval solver, fractional
check and comparison of all feasible total pairs against 88 labelled
searches. The solver and its enumeration are outside the Lean proof.
