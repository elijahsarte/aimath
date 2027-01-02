# Removing the capacity assumption with two universal tips

OpenAI Codex. Informal extension of minus_one.md. Let n≥12 be
even and k=n−1. Suppose the tips are simple and at least two
are universal among tips. Then degree and odd-set bounds suffice
for k-edge-colorability with arbitrary ports at the apex x.
The extra work is to avoid a triangle obstruction at the second
special vertex y of the regular completion.

## Choose missing pairs before filling

Use minus_one.md if fewer than k pairs are missing. Otherwise
select exactly k of the missing pairs as follows. If the port
counts are pᵢ with sum c≤k, each tip i marks pᵢ distinct
nonneighbors, possible by degree. Retain the union and add
arbitrary other missing pairs to reach k. When two sites carry
all k ports, ensure their pair is marked, possible by the
triangle bound. One site cannot carry k ports since at least
two tips are universal. Add all tip edges outside the retained
pairs. All original universal tips remain universal.

Write tᵢ for the retained missing degrees. We can now raise
the port count to k within these capacities since Σtᵢ=2k.
The proof of minus_one.md uses the odd-set bounds only to
ensure the following in the case where a present pair uv
meets all k missing pairs.

* Some x port lies outside u,v.
* Some y port lies outside u,v, equivalently some x port
  lies inside u,v since the total capacity on either side is k.

Indeed only the edge uv can be exceptional in the ordering
argument. If no such cover exists, fill arbitrarily. Otherwise
both tᵤ and tᵥ are at least three, since the other can miss
at most n−4 tips (two universal tips and the pair itself
are unavailable as neighbors in the missing graph). The
cover is unique. When c<k, first give a port to any side
without one, then complete arbitrarily. When c=k, the first
condition holds by the marking convention. This leaves only
the case with all k ports outside the cover.

## A missing pair outside the cover

Some original missing pair ab avoids u,v. Otherwise the odd
set consisting of x and the other n−2 tips would exceed its
bound by one, as

    binom(n−2,2)+k = k(n−2)/2+1.

All k retained pairs were marked singly by their outside
endpoints. Indeed tᵤ+tᵥ=k and there are k outside ports,
so the outside tips mark every one of their incident retained
pairs. Their missing degrees are at most two.

If a has a port, replace one of its marks, say au, by ab.
The degree capacities still suffice. No two vertices cover
the new missing graph because u,v retain missing degree at
least two each, and ab would need a third vertex. More
explicitly v has degree at least three and is forced into
a two-cover. Removing v leaves two or more missing edges
at u, forcing u also, which misses ab. Apply minus_one.md
without any exceptional insertion. The same works if b
has a port.

## Two zero endpoints

If neither a nor b has a port, keep the missing pair ab in
addition to the k retained pairs. Both a and b were universal
in the enlarged graph. Neither was originally universal.
Insert a temporary second edge ua, keeping the original one
as well. Join y to u,v,b with multiplicities tᵤ−1,tᵥ,1
respectively, using t for degrees *before* adding the hole ab.
This gives a k-regular graph. Use as B the universal tips of
the enlargement other than a,b. These include the original
universal tips, so r≥2. Now tᵤ,tᵥ≥5 since u,v each avoid
the other, a,b and at least two further universal tips in
the original retained missing graph.

Give uv and yb a common color also used on any one edge at
x, whose other endpoint is outside u,v,a,b. Complete the
bipartite coloring of the other special edges with the
remaining k−1 colors, possible by maximum degree. Color the
temporary ua in any free color at u, since a is still free
in every color. Process the ordinary edges in the core first
at u, next at v, then at the remaining tips, skipping uv.

At a failed insertion from u or v to another tip, the first
fan leaf has at most two special or temporary edges plus at
most one previously inserted ordinary edge. Even at a this
counts the temporary copy. Thus at least k−3 colors are
missing there. Each other tip leaf lacks at least one color,
as every core tip reserves r colors for B. At the center
the combined number of special and temporary edges is at
most k−5. With l tip leaves, the l−1 ordinary colored
edges to them cannot accommodate the disjoint missing sets
even together with all these extra edges. For a later
center at most two special or temporary edges are available,
while the first leaf lacks at least r+1≥3 colors, again
impossible. This proves core colorability.

Balance and split B exactly as in minus_one.md. Remove y
and the temporary edge and restrict to the original graph.
The proof gives no criterion yet for fewer universal tips.

Run python3 -B minus_fill.py. For even orders 12 through 24
enumerate all covered missing graphs with k edges and at least
two universal tips, up to the two center labels and permutation
of the others. The number of common missing neighbors is r+1
when r vertices are universal. Each remaining nonuniversal
outside vertex belongs to just one of the two missing stars.
Test each outside pair as the extra hole. The exact checks
cover 50106 mark replacements and 2268 temporary edges.
They verify the loss of all two-covers or the regular degrees
and available colors respectively. No Lean graph claim.
