# Exterior coloring for every gap at least two

**Informal theorem.** Let X be a finite loopless multigraph with apex
x and t other vertices (tips). Repeated edges must touch x. Suppose
maximum degree is at most k, each triangle has at most k edges counted
with multiplicity, and k ≥ t+2. Then X is k-edge-colorable.

Take an edge-minimal counterexample and discard isolates. A graph with
no apex edges is simple and colorable by Vizing. Use the critical fan
lemma of fan.md: for q=k−t at least s≥q+2 tips are saturated. The
following new choice of core avoids any upper bound on k.

## Choose which kind of vertex to detach

Write m(v) for ports to x. Let a count tips with at least two ports.
Each saturated tip costs at least q+1 ports. Each v chooses exactly
max(0,m(v)−q−1) distinct tip nonneighbors as marks, possible by
its degree bound. Let E count marks with multiplicity. Classify the
tips outside the a as follows.

* P marked singletons and C unmarked singletons (one port each).
* W zeros marked at least twice, D zeros marked exactly once, and
  any number of unmarked zeros.

Include the a, P and W in A. Include also the smaller of the C and
D classes, breaking ties arbitrarily. With h=|A| and r=t−h,

    E ≥ P+2W+D,
    k ≥ 2a+s(q−1)+E+P+C ≥ 2h+s(q−1) ≥ 2h+2q.

Thus r≥h+q and qr≥k. In particular the remaining set B is nonempty.

## Allocate stubs

Color the original induced graph on A and x by edge minimality.
Retain the original core, complete B to a clique and require all
A–B pairs except the marked pairs. Every v in A still has degree at
most k since all its selected nonneighbors are retained as nonedges.
Each v can therefore assign distinct free colors to its required
stubs into B. Do the same at x for the remaining single ports.
There are two cases.

1. If D was included, all h tip groups have r stubs. Only x can have
   a partial group. Use the original splitting in detachment.md.
2. If C was included, x has no stubs. The h tip groups have r stubs
   each except for D omissions, one at each privately marked zero.
   In particular D≤r. Use the aggregate constraint below.

Each color load L is at most h+1≤r. There are at most (h+1)r stubs.
Consequently the sum of floor((r−L)/2) over all k colors is at least
(kr−(h+1)r−k)/2 ≥ r(r−1)/2 by qr≥k. Allocate that many loops
(r choose two) among colors within these capacities.

## Integral splitting with an omission bound

In case 2, when n vertices remain merged, the original h groups have
sizes at most n and total hn−d for some 0≤d≤n. Previously exposed B
vertices have full groups of n stubs. The loop count is n choose two,
and each merged color degree is at most n, counting loops twice.

Use the group-to-color flow from detachment.md. Require one stub from
each full group and at most one per other group, n−1 loops and at
most one edge per color, mandatory for colors of degree n. Route
the h original group supplies through one common node whose incoming
arc has lower and upper capacities floor(h−d/n) and ceil(h−d/n).
Each group still has its individual arc. Sending 1/n per stub and
2/n per loop is feasible, including at the new node. This is a
network with integral bounds, so it has an integral feasible flow
(close sink to source by a return arc).

Thus at most one original group is omitted at the new vertex, exactly
one when d=n and none when d=0. The updated deficit is between zero
and n−1. Each chosen loop becomes a stub of the new full group.
Each selected color loses one merged degree and every full old group
loses one stub, maintaining the invariants. At the end the omission
sets are disjoint and their sizes agree with the prescribed counts
at every owner. Permute the detached vertices to match these sets
and the vertices with no omission. Case 1 uses a permutation for
the single ports instead. Restricting to X gives the contradiction.

This proves the contracted exterior assertion subject to the informal
fan and integral splitting arguments. It does not color the interior
of a tight set or settle the Overfull Conjecture. private_marks.py
checks the budget and update arithmetic, not edge-colorability.
