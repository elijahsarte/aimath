# Disjoint stable menus

For a fixed shift t, purchase (x,y) covers the integer interval
[e-y,x+t]. Give each request a start s and a common finish H = e+t.
Requests with s > H are vacuous. A purchase may serve only one request,
even if several requests need the same split. Repeated purchases have
distinct indices.

The exact feasibility test at every integer i <= H is

    number of purchases covering i >= number of starts <= i.

Necessity follows by taking one distinct witness per active request.
MenuPacking.lean proves sufficiency in pack_suffixes. The two list
permutations account for all requests and all purchases including
unused ones. With d starts at zero, pack_menus produces d disjoint
covers. In particular, for H >= 0 the maximum number of full menus is
the minimum depth on [0,H]. The result concerns fixed intervals only.
A pebbling application must separately justify that the purchases
can be realized together.

## Why any hit works

Take the earliest unfinished start s and any interval containing s.
Remove that occurrence and move this start to the right endpoint plus
one. Before s the new demand is zero. From s through the endpoint both
sides of the test decrease by one, and afterwards neither changes.
Recursion consumes one purchase. Prepending that purchase to the
advanced request restores its whole suffix.

The earliest-start rule matters. For H = 1, take starts 0 and 1 and
intervals [0,1] and [1,1]. Giving the long interval to the later
request first strands the earlier request.

## Certificates and reproduction

menu_packing_checks.py keeps requests in a minimum heap and eligible
purchases in a maximum heap by right endpoint. Starts never retreat,
so expired purchases can stay buried. If the maximum falls short,
the current split certifies failure for the original input. At that
split each previous purchase removed from supply also removed one
unit of demand whenever it covered the split. Time is O((n+d) log(n+d+2))
and space O(n+d) for n purchases and d requests.

From this directory in PowerShell run

    lean -o StableMenu.olean StableMenu.lean
    $env:LEAN_PATH = "."
    lean MenuPacking.lean
    python -B menu_packing_checks.py

The checker enumerates allocations independently for up to four
purchases and three requests on small domains, including negative
starts, empty intervals and repeated points. It also checks a pair
of instances with coordinates of size 10^50.

## Maximum service when full packing fails

Write D(i) for active requests and C(i) for purchase depth. Then the
minimum number of requests to reject is

    K = max({0} union {D(i) - C(i) for integer i <= H}).

This maximum exists even on the unbounded left domain since the
positive values are integers bounded by the request count. Any packing
leaving k requests out must satisfy D(i) <= C(i) + k. Each active
served request contributes at least one purchase at i, and disjointness
allows us to sum these contributions. Conversely, sort starts in
increasing order and drop the first K. At every split the remaining
demand is exactly max(0, D(i) - K), so pack_suffixes applies. This is
why one takes the largest shortfall across splits, without summing
shortfalls. The same rejected prefix repairs all of them.

MenuDeficit.lean proves necessity for arbitrary input order in
CanSkip.bound and the equivalence for sorted starts in canSkip_iff.
The result optimizes request count. It makes no claim about priorities
or varying request deadlines.

For example, take H = 4, requests starting at 0 and 2, and purchases
[0,1] and [3,4]. The deficiency peaks at 2 at split 2. Adding [2,2]
reduces the peak to 1 and the later request can now be served.

menu_deficit_checks.py sweeps changes in D-C at starts (+1), nonempty
interval entries (-1) and the first integer after each exit (+1),
combining ties before measuring the peak and ignoring events past H.
A positive peak gives an independently checkable upper bound on service.
The returned menus attain that bound, with None marking rejection and
an empty list marking a served vacuous request. Sorting and packing
take O((n+d) log(n+d+2)) time and O(n+d) space, counting integer
operations. The small-instance oracle enumerates purchase owners and
counts fully covered requests using bit masks.

After building StableMenu and setting LEAN_PATH as above, run

    lean -o MenuPacking.olean MenuPacking.lean
    lean MenuDeficit.lean
    python -B menu_deficit_checks.py
