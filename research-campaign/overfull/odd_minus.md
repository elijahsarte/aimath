# Odd shores with one fewer color

OpenAI Codex. Informal theorem. Let n≥21 be odd and k=n−1.
Consider a loopless multigraph on n tips and an apex x with
simple edges between tips. The degree and odd-set bounds
for k colors suffice for a proper k-edge-coloring.

## Reduction to a clique of deficient vertices

Fill x to k by apex_fill.md. Add ordinary tip edges as long
as all bounds hold. Write F for the number of missing pairs,
tᵢ for missing degrees, pᵢ for port counts at x, and

    L = F−k/2,    mᵢ = tᵢ−pᵢ,    Σ mᵢ = 2L.

These mᵢ are the degree deficits. The odd set omitting tip
i spans k²/2−L+mᵢ edges, so mᵢ≤L. If equality ever holds,
color the remaining k tips with x by even_small.md. Each
color misses exactly one vertex there. At each vertex use
distinct free colors for its edges to i. The free color sets
are disjoint, so this completes the coloring.

Now all mᵢ<L. Call the saturated tips S and deficient ones U.
Every two tips of U are adjacent. Indeed adding such an edge
preserves degrees and every odd bound omitting one vertex
(the one omitting x is also strict since L>0). For smaller
odd sets without x use simplicity. For x with s even tips,
4≤s≤k−2, a clique and all k ports fit since
s+1+2/(s−2)≤k. A triangle obstruction would require the
two deficient sites to carry all k ports. Every other tip
then has zero ports and any missing neighbor makes it
deficient. But the two sites together have at least k+2
missing incidences, so some missing pair joins one of them
to a third deficient site. If both sites have positive ports
that pair can be added safely, contradicting maximality.
A single site carrying k ports cannot be deficient.

Let J count the missing pairs within S. Counting from S gives

    F+J = Σ_{i∈S} pᵢ = k−Σ_{i∈U} pᵢ.

In particular F≤k. Pair the deficits with L temporary edges
inside U, allowing repeated pairs. This is possible since
no deficit exceeds half the total. Repeatedly pair two
largest positive deficits, preserving this inequality.
If desired, two specified vertices of deficit one can be
paired first since every deficit is strictly below L.

Give the ports distinct colors. Give every temporary edge
its own distinct color avoiding the port colors at its ends.
There are at least F choices for each since U has at most
k−F ports. We have a k-regular completion with all extras
(ports and temporary edges) colored. Every tip has exactly
tᵢ extras. Temporary edges always duplicate ordinary edges.

## High centers

No present pair uv meets k missing edges. Indeed that would
require F=k, hence J=0 and p=0 throughout U. Two S endpoints
would violate the triangle bound. Two U endpoints would
have mᵤ+mᵥ=k=2L, impossible. With one of each, the two
missing stars have disjoint outside neighbors, of which
there are only n−2=k−1.

As below, remove a set B of tips. Insert ordinary edges in
the core at centers of missing degree at least three in
decreasing missing degree, toward unprocessed tips. When all
tips in the core have at least one edge to B, minus_one.md
applies verbatim. For l tip leaves of a failed fan the center
has at most l−1+t colored edges to leaves since we count
all extras separately. With s the first leaf's missing degree
and j its earlier ordinary neighbors, it misses k−s−j colors.
Thus k≤t+s+j and the earlier counting argument forces the
excluded cover. Temporary copies cause no change in the count.

If only one tip z has no edge to B, missing all of B with
|B|≥2, put the insertion to z last at each center while z
remains unprocessed. The saturated-leaf argument of
leaf_families.md still works. A temporary edge to z could
bring z into the fan earlier, but then the ordinary edge to
z is still uncolored, so z cannot yet be saturated. Thus a
saturated additional leaf z has already been processed.
For clarity, failure now requires k≤t+s+j+1. If b of those
j neighbors miss the center, then

    2(F−t−s) ≥ jt−b+2.

When z is among the j neighbors its omissions to B contribute
at least two extra ends in B. Otherwise z misses the first
leaf and contributes at least t−1 additional ends. Hence
jt−b≤2j. For j>0 this forces t=3 and j=b≤3, giving k≤10.
For j=0 there is at most one omission outside the two stars,
but z has at least t−1 there and t≥(k−1)/2.

## Universal tips

If at least two tips miss no edges take all of them as B.
Every first leaf at a low center (t≤2) misses at least three
colors including the current edge. This finishes as in
minus_one.md, including balanced splitting. With just one
universal tip w remove it and use minus_buffer.md if there
is any missing-degree-one tip. The later-edge order there
uses only t and the ordinary missing graph. A coloring of
the core extends at w by disjoint missing colors.

Otherwise F=k and the other tips form missing cycles,
alternating S and U. In one cycle take two S tips at distance
two as B, keeping w in the core. They each have two ports.
Use cycle_repeat.md, reserving edges to w until last. Its
fan bounds count at most two extras at every tip, including
temporary edges, and w has none. At the split, common port
demands match at x, and each side has at most one private
omission. Hence the balanced pair split applies.

## Leaves without a universal tip

There are at least two leaves in the missing graph by degree
sum. Two belong to the same class S or U. Otherwise there
are just two leaves and F=k, giving a bipartite missing path
and even cycles. Since n is odd, the path has odd order and
its ends belong to the same class.

Prefer two U leaves if available. Otherwise use S leaves.
Within the chosen class take two with different missing
neighbors if possible. When all have a common missing neighbor
z take two U leaves or **all** S leaves, respectively. These
selected tips form B. For U leaves pair their two deficits
together before pairing the rest. Thus the edges from B to
the remaining tips are ordinary and the port counts in B
are identical, zero for U or one for S.

With different missing neighbors apply the high-center
argument and then the low order of two_leaves.md, including
the early edge between marked degree-two tips. With common
neighbor z use the saturated-leaf version above and process
z first among low tips if still present. At z the first
leaf reserves at least two colors and the other tip leaves
also reserve two. Thereafter the first leaf always misses
at least r+1 colors with r=|B|, and at most one additional
tip leaf is saturated. This suffices for r≥3 or t≤1.

### Common neighbor with r=2

For two S leaves, x reserves two colors. Every center seeing
x works since either x supplies two extra missing colors or
a port is lost from the upper bound. There are at most three
leaves overall by the choice rule. The total excess above
two among high tips is at most one, so there is at most one
high tip of degree three. After removing B and processing
the high tip and z there remain at least three tips seeing
x, since at most seven ports have been excluded. First add
edges between remaining tips without ports, each of which
still has a later edge to a tip seeing x. Four missing
colors at the first leaf suffice. Finish at centers seeing x.

For two U leaves, z is in S. Every remaining low center in U
works. Indeed with l tip leaves, if z is absent then the
usual bound works. If z is an additional leaf the lower
bound is 3+2(l−2), against l+1. Hence l=2 is necessary.
The three colors missing at the first leaf must occur at
the center on edges to z or x, since no edge to the first
leaf can carry one. There is at most one edge to z because
z is saturated in the original enlargement, and at most one
port since the center has positive deficit and t≤2.
This is impossible.

It remains to give each still unprocessed S tip a later
edge to U while inserting edges internal to S. If any
further U leaf exists it misses only z, so it suffices.
Otherwise there are exactly two U leaves. If there are many
S leaves we may instead choose two S leaves with distinct
missing neighbors and use that case, or all S leaves with
a common neighbor when there are at least three. Thus assume
at most two S leaves. Then there are at most four leaves in
total and F≥k−1. High tips have total missing degree at most
six, since their excess is at most two. Of the 2F−k≥k−2
units of deficit at most eight have been removed or processed
(z has zero deficit). At least three unprocessed U tips
remain. Each S tip misses at most two of them. Insert the
edges within S with this later edge available, then finish
at U centers.

## Splitting

For a pair B balance the core coloring and apply pair_switch.md.
There is at most one private ordinary omission on each side.
The two U leaves have both an ordinary and a temporary edge
between them, so use d=2 in that argument. All other paired
demands coincide except at the possible two opposite terminals.
For a larger group of S leaves all have the same incidences
and form an ordinary clique. Use the balanced loop filling and
integral detachment of minus_one.md. Remove all auxiliary edges.
This proves the claimed coloring subject to the informal fan
and splitting proofs. The unrestricted Overfull problem remains.

Run python3 -B odd_minus.py. The exact checks cover 8498
deficit partitions for 2≤L≤14 and all 5660 of those with
two specified unit deficits available. For even k from 20 to
100 there are 23206 extra-edge budgets, 1148 smaller-set
tests, 164 low-degree profiles, 4920 general fan tests,
41 short fan cases and 2501 two-star bounds. The path parity
test has 22 representatives. This checks the numerical
reductions and pairing algorithm, leaving graph arguments
informal.
