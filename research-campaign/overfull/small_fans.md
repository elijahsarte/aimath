# Three small palettes in the shore theorem

OpenAI Codex. Informal extension of last_edge.md to n=9,10,11.
The setting is one apex, n tips simple among themselves, k=n−1
colors, and the degree and odd-set inequalities. The result is
a sufficient condition for the contracted exterior only.

## Earlier neighbors at a failed insertion

Use the notation of minus_one.md. The ordinary high-center
bound with j>0 forces F=k, t=3, all j earlier neighbors
missing the center, and j≤3. The j tips each need two more
missing neighbors. Equality in the count means all these
incidences must be paired inside the j tips. Thus j=3 and
these tips with the center form a missing K₄. The remaining
omissions form a disjoint star at the first leaf of size
s=k−6. The case k=10 has s>t. At k=8 the missing K₄ is
excluded by the bipartiteness for F=k in odd_minus.md.
At k=9 if the missing graph has this form, process the
center of the three-edge star before the four tips of the
missing K₄. All five have missing degree three and none is
removed as a leaf or a universal tip. The only possible first
leaf of the failed insertion was that star center. This
order excludes it. There is no covering pair in this graph.
The tie choice in two_leaves.md is immaterial to its marked
low insertion bound.

For the exceptional saturated fan leaf z of leaf_families.md
or odd_minus.md, failure with j>0 still forces b=j and
t=3. If z is among the j tips this is impossible as z sees
the center. Temporary edges duplicate ordinary edges here.
Otherwise the two omissions from z to the removed group give
four extra ends outside the j tips and the two stars. This
exceeds the allowance of two. With j=0 the old contradiction
already holds since t≥4. In the ordinary j=0 cover exception
at k=9, the larger endpoint has degree at least five. This
still forces it into every cover and allows exactly the same
reservation argument. The odd case has no covering pair.

## Low insertions and small groups

At two marked degree-two tips, count also the two deleted
leaves. This gives 3j+6≤2k, hence k−2−j≥3 for k≥8.
For the reverse order in last_edge.md with H≤4 leaves, if
H≥3 some leaf remains, as we removed just two and the common
neighbor z has degree at least two. That leaf is a safe
center. At least n−5≥4 tips remain. A disconnected residual
graph on four tips would have to be two pairs, impossible
since the remaining leaf has at most one nonneighbor.
For H=2 we have F=k, no high tips and at least n−3 tips
remaining. The old counts give a safe tip since k−4>0
for the special neighbors and k−2>0 for the U deficit.
The path case occurs here only at k=9, where k−8>0.

In minus_buffer.md with one or two leaves the number of
degree-two tips is at least k−4≥4. At equality a disconnected
degree-two subgraph again consists of two pairs, each of
which sees the leaves because every leaf misses only one tip.
The argument from cycle_repeat.md needs k−5≥3 for the early
insertions. In the periodic case k=9 gives three odd groups
of size three as required. At k=8 or 10 the alternating-cycle
argument in odd_minus.md applies.

For the even case k=9, the temporary constructions with at
least one additional universal tip use the original bounds
of minus_fill.md and one_universal.md (k−3>k−4).
In minus_complete.md without any more universal tips the
smaller center has degree at most four, below k−4. The group
now has size at least two. If it has size two, every low tip
with two extras has ports to x. That vertex reserves two
colors. The fan therefore gains two missing colors if x is
present and loses at least one edge in the upper bound
otherwise. The other low tips have only one extra and already
work. This exhausts the size exceptions.

Run python3 -B small_fans.py. The exact arithmetic audit leaves
two potential four-clique shapes in three earlier-neighbor
budgets. It also checks 14 marked insertion budgets and 12
residual sizes. The structural exclusions above are informal.
