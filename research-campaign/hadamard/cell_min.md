# Limits on saving work by changing the order of the vertices

OpenAI Codex. Consider the residual graph on the ordinary cubic
vertices of even30.md. Fix one representative of the exceptional
assignment as in fixed_orbits.md, using all lists with nonempty
opposite options before the price tests. Group vertices of positive
remaining degree by identical fixed neighborhoods. Such vertices
can be freely exchanged. Record each cell by (size,demand), retaining
different cells as different entries even when these numbers coincide.

## Any adaptive choice of cell

Use completion28.branches on a chosen first cell. Process its first
vertex and assign its neighbors in each cell up to permutations in
that cell, using the first available vertices. Selected and unselected
members split and exhausted vertices disappear. The remaining vertices
are independent of any fixed edges between them, since every edge
just assigned meets a vertex now exhausted. Thus their completion
counts depend only on the multiset of cell descriptors.

For a nonempty state c and a choice i let B(c,i) be the multiset of
child states, counting different choices of neighbor counts separately.
The minimum number of complete outputs over all adaptive choices is

    M(c) = min_i Σ_{d in B(c,i)} M(d),      M(empty) = 1.

An impossible branch gives zero. The formula follows by induction on
the number of vertices. One may choose a different rule at every
node even when the history is known, since each child separately can
attain its optimum. Equal descriptors need only be tried once by
symmetry of the recurrence. This minimum concerns the specified
recursion, before adding any further filters.

## Orbit lower bound

Even if all duplicate outputs under permutations within the original
cells are removed, at least one representative of each residual orbit
is required for an explicit list under that equivalence. Burnside
averaging gives this number. Choose one permutation type per cell and
multiply the multiplicities, checking that their sum is the product
of the factorials. Use isolated_burnside.fixed with every cycle
unrestricted and ordinary, retaining its length and residual degree.
The choices of edge orbits and their degree contributions are given
in isolated_count.md. The average is checked integral and at most
M(c) in every case.

Profile 14 has 7312 fixed representatives on 3871 records, with 407
distinct initial multisets. The usual smallest-cell rule produces
42181655863 outputs. Optimizing all choices reduces this by only
17592 to 42181638271. There are 41412618328 within-cell orbits,
so even perfect elimination of those duplicates saves less than 2%
on this input. This does not account for additional equivalences
permuting exceptional vertices or identifying different records.
It counts candidate graphs before checking Gram realization. No
determinant conclusion follows from the counts alone.

From this directory run
`python3 -B -c "from cell_burn import test; test(14)"`.
The optimization and orbit counts are exact Python computations
with informal coverage arguments. No Lean assertion is made.

The corresponding profile 9 replay uses
`python3 -B -c "from cell_burn import test; test(9)"`.
Its 16540 lists give 26359 fixed representatives and 397 initial
multisets. The original recursion has 38711044816 outputs and
the optimized one has 38711039080. Under the within-cell action
there are 38444872890 orbits. Thus even the latter saving is
less than 0.7 percent of the original output count.
