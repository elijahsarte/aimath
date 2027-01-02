# Distinct port colors on seven vertices for every palette

OpenAI Codex. Informal proof with exact finite checks. Let H be a
simple graph on seven vertices with nonnegative port counts pᵥ.
For any integer k≥0 there is a proper k-edge-coloring in which
all ports have distinct colors exactly under these conditions.

* The total port count is at most k and deg(v)+pᵥ≤k.
* For odd S, e(S)≤k floor(|S|/2).
* For even S, e(S)+p(S)≤k |S|/2.

Here e(S) counts internal edges and p(S) counts the ports in S.
Joining all ports to one new apex makes this the ordinary degree
and odd-set test for a loopless multigraph. Necessity follows by
counting each color as one matching.

## Removing one color on larger shores

The following induction step works for **every odd shore order
n≥7** and k≥n+1. By apex_fill.md add ports to reach total k.
Choose x with largest port count. Remove one port at x for the
next matching. The support of the port counts is unchanged since
pₓ≥2. We can extend the matching to meet every shore vertex of
total degree k while avoiding any further use of x.

Indeed list the saturated vertices other than x in decreasing
order of port count, starting at index j=1. At position j we have

    2 ≤ k−n+1 ≤ pⱼ,      (j+1)pⱼ ≤ k.

Thus k≥2(j+1) and the internal degree k−pⱼ is at least
kj/(j+1)≥2j. If still unmatched, at most 2j−1 vertices
are unavailable including x, so a free neighbor exists. Add the
edge. Finally extend to any maximal matching avoiding x.

After deleting the chosen matching, the degree tests hold at
q=k−1≥n. Odd subsets of the shore pass by simplicity. For an
even two-set only an edge containing all remaining ports could
fail. Such an edge was forbidden already because port support
did not change. For even size 4≤s≤n−3,

    s(s−1)/(s−2) = s+1+2/(s−2) ≤ n ≤ q.

Hence even adding all q ports to a clique passes the test.
At size n−1 the same reasoning works when q≥n+1. For q=n
the clique plus all ports exceeds the cap by exactly one.
But a surviving clique on n−1 vertices would contain at most
one vertex matched outside it (including to the apex), and no
internal matching edge was deleted. Two of its unmatched vertices
could have been paired, contradicting maximality. This completes
the reduction. Color the residual instance and restore the removed
matching in a fresh color, then forget any added ports.

## Base cases and exact coverage

For k=0,1 the degree conditions suffice. At k=2 each component
after adjoining the apex is a path or a cycle, with a parallel
pair counted as a two-cycle. The odd-set inequalities forbid odd
cycles. For k=3,4,5 use seven_ports.py and repeated_colors.md.

At k=6,7 fill the apex first. Enumerate every one of the 1044
simple seven-vertex representatives and every ordered weak
composition of k into seven parts. The degree and even-set tests
are checked directly. For odd sets of size below seven the clique
bound suffices. Enlarge the internal edge set to a maximal feasible
one at fixed p. A missing edge can be added exactly when both
ends have spare capacity, the number of edges is below 3k, and
no tight even set contains both endpoints. Thus it suffices to
color just the maximal assignments. The checked backtracking
routine of seven_ports.py constructs disjoint colors for all
ports first and verifies every internal edge independently.
The additional k=8 run tests the first induction step.

Run python3 -B all_palettes.py. All enumeration is over integers.
The graph argument and exhaustive coverage remain outside Lean.

## Prescribed colors across an arbitrary cut

For two shores of seven vertices, the test in repeated_colors.md
now works for any cut size and any k. Reject partitions using
more than k classes or with a repeated class failing to be a
matching. For each nonsingleton class choose an internal matching
on each shore avoiding that class's endpoints. Require all these
internal matchings to be edge-disjoint. Remove them and their
cut classes and test the residual shore inequalities with one
fewer color per removed class, counting singleton ends as ports.
A successful choice is necessary by restricting any coloring.
It is sufficient by the theorem and by permuting residual colors
to align the singleton ends. The choices on the two shores are
independent. This need not be an efficient algorithm for a large
number of classes.

The counts for six and seven colors are 555380 and 1332480 feasible
assignments respectively. The 359 and 354 maximal cases include
every maximal pair up to relabeling, with multiplicities possible.
They have respectively 14 through 18 and 15 through 21 internal
edges. PaletteStep.lean checks five scalar steps with warnings
as errors under Lean 4.37.0-rc1 and standard axioms. These include
the available neighbor bound and both larger even-set inequalities.
The matching construction itself remains informal.

## Independent check for very small cuts

Run python3 -B boundary_small.py for cuts of size two or three
and the palette of five. As in port_patterns.md, a failure of
distinct colors implies both shores have at most fourteen edges.
Permute the offending shore against the other. Test only a single
repeated pair or triple, dismissing a simple comparison only when
an even-set violation on one side has all its port ends in a tight
odd set on the other. Such a union violates the odd-set inequality.
The two runs check 19406 and 49097 assignments and 4 and 140
signature comparisons. Each surviving comparison admits a common
color pattern. This smaller obstruction test has no general
extension to four cut edges by repeat_sharp.py.
