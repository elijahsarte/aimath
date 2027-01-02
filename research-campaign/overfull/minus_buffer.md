# Keeping a later edge free with just one universal tip

OpenAI Codex. Informal extension of minus_one.md. For even
n≥12 and k=n−1 assume at least one universal tip, the degree
and odd-set bounds and kn/2 edges including ports. Then the
graph admits a k-edge-coloring unless the graph of missing
tip pairs consists of an isolate and disjoint cycles on the
other n−1 vertices. The conclusion also holds without total
tightness when fewer than k tip pairs are missing.

With two universal tips use minus_fill.md. Let B be the
single universal tip. Use the notation of minus_one.md,
again adding ports when F<k then completing with y. The
splitting at r=1 is immediate. The core on the other k tips
and x,y has k(k+1)/2 edges. In any proper k-coloring each
color misses a single vertex, necessarily a tip, and each tip
misses one color. Give these colors to the edges to B.

Keep the original order for tips of missing degree at least
three. All the fan leaves that are tips still miss at least
one color. The ordering bound in MinusOne.lean therefore
still applies whenever the center has missing degree at least
three. In a possible exceptional pair each endpoint misses at
most n−3 tips (itself, the other endpoint and the universal
tip are excluded), so both miss at least two. Reserve the
color as in minus_one.md. In particular the earlier argument
uses the odd-set bound for the added vertex only at F=k.

## Finishing the low degrees

Let L and T consist of tips of missing degree one and two
respectively. For a present edge with one endpoint in L
use the fan centered at that endpoint. The first tip leaf
misses at least two colors, the others at least one apiece.
The l tip leaves thus miss at least l+1 colors while there
are at most l−1+1 colored edges to all leaves. Such an
edge can always be added last.

For an edge between tips of T, suppose one endpoint has a
further uncolored edge within the core. Take this endpoint
as the first leaf. Now it misses at least three colors, so
l+2 are required and at most l+1 are available. It suffices
to order all edges induced by T so that at each insertion
some endpoint has a later edge to T or L.

If L is empty, the sum of missing degrees is at least 2k,
and 2F≤2k forces the stated exceptional case. Otherwise
every component induced by T in the present graph meets L
by an edge. Indeed if |L|≥3 each tip of T meets L. When
1≤|L|≤2, the excess over two at tips with higher missing
degree is at most |L|. Hence |T|≥k−2|L|≥7. The present
graph induced by T is connected, since a disconnected graph
with at most two nonneighbors per vertex could have at most
four vertices. Each vertex of L misses only one tip, so the
component has an edge to L.

Choose a spanning tree in each component rooted at a tip
with a neighbor in L. Insert nontree edges first. In a
nontrivial component each vertex has an uncolored tree edge.
Next insert tree edges from the leaves toward the root,
so the parent still has its edge upward or the reserved edge
to L. Finally insert all edges incident with L that remain.
This constructs the core coloring.

Run python3 -B minus_buffer.py. For up to eight low tips with
one through four leaves, taking at least five degree-two tips
when there are at most two leaves, enumerate each internal
missing pattern respecting the degree caps. Starting at the
edges to L, grow a reverse order of edges sharing a vertex
with the current list. Independently test for a later incident
edge at each forward insertion. The 143789 patterns passed
1823189 insertion steps. This finite check leaves the general
graph proof informal.
