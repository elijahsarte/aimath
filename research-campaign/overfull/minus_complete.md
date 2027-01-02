# Even shores without a capacity or universality hypothesis

OpenAI Codex. Informal theorem. Take even n≥20, k=n−1 and a
loopless multigraph on n tips and an apex x. Assume simplicity
among the tips. It has a proper k-edge-coloring if and only if
every degree is at most k and every odd vertex set S spans at
most k(|S|−1)/2 edges. This extends path_ends.md below capacity.
The full Overfull conjecture remains open.

## Completion criterion

Necessity follows by counting matchings. Write pᵢ for the
multiplicity to x, c for their sum and F for the number of
missing tip pairs. We have c≤min(F,k) by the bound for the
whole set and the degree of x. Use path_ends.md for F<k.

For F≥k choose k missing pairs as in minus_fill.md. Each tip i
marks pᵢ distinct missing neighbors. Retain their union plus
enough other omissions to reach k, adding every other tip edge.
If c=k and only one site has ports, that site has no tip
neighbors. Color its star separately and use sums modulo the
odd number k on the remaining k tips. If two sites carry all
k ports, their pair was absent by the triangle test. Require
one of them to mark the other.

Write tᵢ for retained missing degrees. Complete x to degree k
within these capacities and give the remaining k incidences to
a second vertex y. This is the regular completion of minus_one.md.
The proof in path_ends.md and its prerequisites works provided
each special vertex has a neighbor outside any **present** tip
pair uv meeting every retained omission. Indeed this is the only
use of the extra odd sets in the tight argument, at the reserved
first edge in minus_one.md, minus_buffer.md, two_leaves.md and
leaf_families.md. The path and cycle arguments use no extra tests.
A tip of missing degree k has no ordinary edge to insert and
cannot be an ordinary fan leaf.

If such a pair exists, tᵤ+tᵥ=k. Its larger endpoint has degree
at least three and is forced into every two-cover. If the other
has degree at least two it is also forced. Otherwise the larger
endpoint has only one present neighbor, again giving uniqueness.
Each side of the pair (inside and outside) has total capacity k.
Thus we need an x port on each side. For c<k give one to each
empty side before filling. When c=k the marking rule ensures an
outside port. It remains to handle all k ports outside the pair.

## Changing a mark

All outside tips now have pᵢ=tᵢ≤2. There must be some original
missing pair ab outside u,v. Otherwise the odd set of x with
the n−2 outside tips spans binom(n−2,2)+k edges, one too many.
If a has a port, replace a retained omission au by ab, exchanging
labels if necessary. Port capacities still suffice. No cover
can carry k ports since each site has at most two. If u still
has positive missing degree, each center has an omission to a
positive site, so any zero-port cover needs both u,v and misses
ab. If u now has degree zero, v retains k−1 omissions, forcing
v and its only present neighbor u, again missing ab. This also
works with b in place of a.

## Two zero endpoints

Suppose pₐ=p_b=0. Both were universal among tips immediately
before retaining ab. If any additional universal tip remains,
apply the temporary edge construction of one_universal.md
to these retained stars and ab. That proof only needs the
extra universal tip in the enlarged graph.

Otherwise the outside tips consist of a,b, three common missing
neighbors of u,v and n−7 single missing neighbors. This follows
by summing their missing degrees to k. Order tᵤ≤tᵥ. Let B be
all r=tᵥ−3≥7 single neighbors in the missing star at v.
They form a clique. Each needs a single port, no y edge and
every tip edge except its edge to v.

Retain ab as an additional omission, add a temporary second
copy of ua, and assign y multiplicities tᵤ−1, tᵥ, 1 at u,v,b.
This is k-regular. Color the special edges before deleting B.
Give yb and an x edge a common color, then color the remaining
bipartite edges in k−1 colors by their degree bound. Use the
common color at uv. Delete B and color the temporary ua in
any unused color at u since a is still free. The ordinary ua
will be inserted separately.

Process v first, then u, skipping uv. For l tip leaves the
failed fan of fan.md can count at most l−1+t at a center of
original missing degree t, charging the temporary copy as extra.
At v the first leaf misses at least k−2 colors and every other
tip leaf misses one or more. Indeed only v lacks a reserve of
r edges to B. Since tᵥ≤k−3 this is impossible. At u the first
leaf misses at least k−3 colors and one additional leaf v may
be saturated. Still tᵤ≤k/2<k−4. At every later insertion the
first leaf misses at least r+1 colors and only v can be a
saturated additional leaf. The center has at most two extra
edges, again impossible.

Balance the core, supply all free colors as stubs and fill
the loops exactly as in minus_one.md. The core groups for v,y
are empty and all others have r stubs, including x. Integral
splitting in detachment.md therefore realizes precisely the
prescribed incidences. Delete y, the temporary edge and any
other added edges. This completes the proof.

## Checks

Run python3 -B minus_complete.py. For every even order from
20 through 40, compress the outside sites by incidence with
the two stars and distinguish up to two per class for ab.
The audit checks 62524 replacements, 264 two-zero constructions
and 9438 fan bounds. MinusComplete.lean passed the direct
Lean 4.37.0-rc1 warning and standard-axiom checks for seven
arithmetic implications, including the preceding path reserves.
The general coloring and splitting arguments remain informal.
