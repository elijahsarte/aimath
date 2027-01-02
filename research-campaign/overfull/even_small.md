# Distinct colors for ports whenever the palette covers the shore

OpenAI Codex. Informal theorem with exact finite checks.
For a simple shore of any order n≥1 and any integer k≥n, join
all ports to one apex x. The resulting multigraph admits a proper
k-edge-coloring exactly when the degrees are at most k and
every odd vertex set S spans at most k floor(|S|/2) edges.
This removes the last order cutoff in even_marks.md.

For k≥n+1 use gap_one.md or private_marks.md. For k=n and
odd n≥7 use zero_fan.md. For n=1,3,5 fill the apex by
apex_fill.md. Sort the port multiplicities and test all sets
of missing pairs. For odd sets inside the shore the clique
bound suffices. For odd sets containing the apex the script
tests each even subset of tips with its port count.

## Even orders n≥8

Repeat even_marks.md. Its analysis above m=n/2 missing
pairs after marking needs only n≥8. In particular F>m
implies z>4, excluding the case of two repeated zeros
covering all missing pairs in the equality test. The earlier
reduction to at most m missing pairs is also unchanged.

In even_tight.md for F≤m, let g count tips isolated in the
missing graph. Keep the original proof if g≥3. For g=2
take both isolated tips as B. All Dᵢ vanish. The only possible
failure of the strict inequality (1) there is an edge between
two tips of missing degree at least two. There are at most
two such tips by E≤2, and if both exist both have missing
degree two. Insert this one edge first after coloring the
special edges. At most six colors are used at its ends, so
a common color is available. Then use the original fan and
splitting argument.

For g≤1, E=2F−n+g is nonnegative and congruent to g
modulo two. Hence E=g and F=m. For g=0 the missing graph
is a perfect matching. For g=1 it is an isolate and a
three-vertex path together with a matching on the others.
At n=8,10 use the finite check below for these two shapes.
Otherwise n≥12 and at least four isolated edges exist.
Pick one endpoint from each and retain **two** endpoints
with the same port count p in {0,1,2} as B.

Only the two opposite endpoints have Dᵢ=1, and both have
missing degree one. There is at most one tip of missing
degree two, with Dᵢ=0. Thus (1) at r=2 can fail only
between the two opposite endpoints. Again insert this
edge first, with at most four colors forbidden. All other
steps of even_tight.md work with r=2. The finite check at
orders eight and ten fixes the missing graph by relabeling,
then tries every port vector of sum n satisfying the degree
test. No restriction on the order of the port counts is used.

## Two, four and six tips

For each possible missing count F fill to min(n,m+F)
ports. The total room is n+2F, and a triangle obstruction
can arise only at n ports. For F≥m choose new sites first
to get at least three positive sites as in even_marks.md.
If starting with n−1 ports at one site, choose a nonneighbor
for the new port. For n=2 at F≥m the pair is missing already.
Sort the resulting vector and enumerate all missing subsets
under degree and triangle constraints.

Run python3 -B even_small.py. It uses dense_apex.cpp to seek
witnesses and independently checks every edge, port and
incidence in Python. The reductions and graph arguments
are informal. No Lean claim for the coloring theorem.

## Consequence

In a vertex-minimal simple counterexample at fixed k under
the order bound of the Overfull Conjecture, a proper tight
odd set of size at least three cannot leave at most k tips.
Indeed restriction to the set is colorable by minimality.
Its contraction has degree at most k at the apex by tightness,
and its odd-set inequalities lift by replacing that vertex
with the tight set and subtracting the tight internal count.
In each interior color exactly one vertex is missed. At each
vertex the number of such colors is its degree deficiency
inside the set, enough to label the incident cut edges.
All these labels are distinct. Permute the exterior palette
to agree on the cut. This leaves larger exteriors and the
absence of such tight sets as unresolved cases.

## Verification record

The exact witness counts at orders one through six were
1, 3, 14, 183, 4344 and 225900. At eight the matching and
path counts were 1107 and 966. At ten they were 8953 and
7846. Every witness used at most four deterministic attempts.
The odd and even loops were checked separately.
