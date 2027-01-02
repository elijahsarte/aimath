# One universal tip at palette n minus one

OpenAI Codex. Informal theorem. Let n≥12 be even and k=n−1.
Suppose a simple graph on n tips has at least one universal
tip. Add an apex x with arbitrary port multiplicities. There
is a k-edge-coloring exactly under the degree and odd-set bounds.
In particular this covers contracted exteriors with one tip
joined to all other tips even when many tip pairs are missing.

Necessity is immediate. Use periodic.md and its dependencies for
total capacity or fewer than k missing pairs. Otherwise choose
k missing pairs by marking and complete to k ports as in
minus_fill.md, with the following modifications. Every retained
graph still has an original universal tip w. For a regular
completion with k missing pairs the proof in minus_buffer.md
and periodic.md uses odd-set inequalities beyond degree and
total capacity only for a present pair uv covering all the
missing pairs. It suffices to ensure both special vertices
x,y have neighbors outside such a pair.

If a cover uv exists then tᵤ+tᵥ=k. Each is at least two
since w is universal. The cover is unique by minus_one.md.
The cases with fewer than k initial ports, or ports on both
sides of this pair, work as in minus_fill.md. Marking forbids
all k ports inside a cover. Thus assume all k are outside.
Every outside tip now carries its retained missing degree
in ports. Choose the additional original missing pair ab
outside u,v by the odd-set argument of minus_fill.md.

## Changing a mark

If a has a port, change its mark au to ab, interchanging u,v
if needed. The missing degrees at a,u,v,b change by 0,−1,0,1.
A new two-cover by a present pair cannot have all x ports
on the pair since each site has at most two. Nor can it have
both sites with zero ports. In fact the retained missing
neighbors of u and v are all positive, and both centers keep
at least one such neighbor. Hence any cover using only zero
sites must contain u and v, which fail to cover ab. The two
special vertices therefore have the required outside neighbors
even if the replacement introduced a different cover. This
argument also works with a and b exchanged.

## Two extra zero sites

Use the temporary edge ua of minus_fill.md if a and b have
no ports. Its two centers now have tᵤ,tᵥ≥4 since w,a,b
are universal before inserting the additional omission ab.
Remove only w when coloring the core. As before reserve the
color of uv at yb and an x edge, then insert the temporary
copy ua. For the ordered insertions at u,v the first leaf
misses at least k−3 colors. All other tip leaves still miss
at least one for w, and the combined special and temporary
count at the center is at most k−4. The same contradiction
therefore applies.

On the remaining tips every tip has one or two special or
temporary edges, counting the temporary copy separately
from the ordinary ua. This is clear at a,b, with one each,
and at the other tips of positive missing degree, with
their ports at x. If there were any further universal tips
before inserting ab, the two-universal argument for these
retained pairs in minus_fill.md already works, detaching
all of them except a,b. Otherwise the positive port total
k is odd, so some outside tip has one port. Thus the set L
of tips with one special or temporary edge contains at least
three sites including a,b. All remaining low tips lack at
most two ordinary neighbors, so each two-edge tip sees L.
Apply the low-degree order from minus_buffer.md, with the
following detail at a. Its temporary edge to u contributes
one to the extra count of colored edges at a even when the
ordinary edge to u also lies in the fan. Therefore its bound
is still l−1+1, exactly as required for L. Finish by attaching
w by the missing colors, and remove every auxiliary edge.

Only the listed reductions are used on an enlarged graph.
No general preservation of odd-set bounds by arbitrary
insertions is assumed. The proof leaves the case without
any universal tip open.

Run python3 -B one_universal.py for the exact two-center
checks through n=24. Of 76272 replacements none produces
another cover by a present pair. Indeed if the center u drops
to degree one then its original missing degree was two.
Both neighbors were common missing neighbors since there
are at least two such neighbors. The other center v must
remain in the cover, so the remaining neighbor of u cannot
partner v in a present pair. The script also checks 2478
temporary-edge budgets. The graph argument remains informal.
