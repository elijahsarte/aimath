# A tree product bound from exceptional two-layer profiles

This is a written proof, conditional on the finite base properties
below. It uses the earlier exact Python computations and separately
checked Lean lemmas. It is not a Lean certification of the tree theorem.

Let G have order p≥8. Fix a vertex r. Assume

* p pebbles suffice for r, and the endpoint bound p·2^h holds on
  G times every path of length h, at the endpoint over r.
* For a donor layer D write B(D)=Σ floor(D_v/2) and E(D)=|D|−B(D).
  If E(D)>p and D cannot deliver to r in an empty neighboring layer,
  then E(D)=p+1, B(D)≥4, all pairs lie at at most two sites in a
  fixed set S_r of size at most two, and any two additional pebbles
  anywhere in the neighboring layer suffice to activate D.
* In the second condition B(D)≥p−5 and p≤9.

The preceding path argument in RESEARCH.md and the exact profiles
apply to the three eight-vertex and nineteen nine-vertex representatives.
The result below therefore applies to all their catalogued spanning
supergraphs as well, by ignoring extra edges in G.

**Claim.** For any finite tree T rooted at t, the product at (r,t)
requires at most p times the rooted pebbling number of T.

## Scalar recursion and pruning

Write H for height in edges. Define R=1 at a singleton and recursively

    R(T) = 1 + Σ_children (R_i − 1 + 2^H_i).

Greedy upward transfers maximize the number reaching the root.
Indeed, if a child subtree has greedy output g, then after receiving
b pebbles from its parent it can send at most floor((g+b)/2) back,
by induction on height. Its net contribution is at most floor(g/2),
since the parent spent 2b. Greedy transfers attain these bounds.

For scalar mass s yielding y at the root,

    s ≤ R−1 + 2^H y.

Sum the child inequalities, using y_i ≤ 2 floor(y_i/2)+1 and
2^(H_i+1) ≤ 2^H. The root's original stock has coefficient one.
Equality is attainable for every prescribed y. For a singleton place
y there. Otherwise give each child an equality example yielding one,
except a tallest child which yields 2y+1. Leave the root empty.
Thus R is precisely the rooted number. Summing the inequality over
the p columns, straight transfers from mass s yield a configuration
of mass Y with

    s ≤ p(R−1) + 2^H Y.                                      (1)

For a nontrivial rooted tree let F be its deepest leaves. For nonempty
J contained in F put W(J)=R(T)−R(T minus J), deleting vertices but
retaining their parents. The drop is identical in the subtree formed
by the union of root-to-F paths. Indeed every vertex on these paths
loses exactly one unit of height if all its deepest descendants are
deleted, and none otherwise (deleted leaves are handled directly).
Shorter branches do not change these differences. Call that union
the skeleton. For W=W(F) and m=|F| the skeleton satisfies

    2W = R(skeleton)−1+m.                                   (2)

For height one W=m. At height h≥2, write a=2^(h−1). Each child
contributes W_i+a/2 to W, since its height drops by one. Substitution
in the recursion gives (2) by induction. For a proper subset of the
leaves of one child its drop is just the internal drop. These formulas
also hold for a single child.

In a minimum-order counterexample at the rooted bound, every such J
satisfies Σ_J E > p W(J). Otherwise send its pairs to the parents,
delete J and apply induction. The same strict inequalities hold for
the deepest leaves of a shorter side branch rooted at its attachment
on a unique longest path, because the longer continuation preserves
the height at the attachment and above.

## Deepest-leaf lemma

Work only on the skeleton, with stock only on F. Require the strict
pruning inequalities for every nonempty proper subset of F. For d≥1
assume

    Σ_F E > pW + (d−1)p·2^(h−1).                              (3)

If m≥2 then d deliveries to (r,root) are possible.

For m=1 we use the following alternative. Set a=2^(h−1), A=pa.
If d deliveries fail then E=dA+1, since delivery of da to r one
step above the leaf suffices and across_exception applies. Withdraw
(d−1)A pairs to make d−1 deliveries, using disjoint p-blocks one
step above the leaf and routing straight. There are enough pairs by
across_exception. The residual leaf still fails to deliver one, with
E=A+1. By spider_reserve its mass is at least 2A−4 and it can send
four arbitrary pebbles straight to the root. In particular two such
residual leaves in different branches give one further delivery,
by using four from one and the endpoint path bound on the other.

For m≥2 and h=1 use the sibling result in RESEARCH.md with k=d−1.
For h≥2 use induction on height. A unary root merely doubles d in
the child inequality (3), by the formula for W. Deliver 2d there
and move to the root. Otherwise there are at least two children.
For each child set

    δ_i = Σ_{F_i} E − p(W_i+a/2),    q_i = ceil(δ_i/A).

These are positive by proper-subset pruning. The sum of δ_i exceeds
(d−1)A. With Q=Σq_i, the total deficit Σ(q_i A−δ_i) is strictly
less than (Q−d+1)A. In particular Q≥d.

A multi-leaf child satisfies (3) internally for demand 2q_i, because
δ_i>(q_i−1)A. Its proper-subset conditions are inherited. It can
therefore serve q_i at the root. A single-leaf branch can do the
same or has the single-leaf exception above, with deficit A−1.
Let t be the number of exceptions. They supply t fewer deliveries,
but pairing residuals recovers floor(t/2). If t≥2, then
ceil(t/2)A ≤ t(A−1), so Q−d≥ceil(t/2), as checked in TreeQuota.many.
For t=0 or t=1 with Q>d the conclusion is immediate.

Finally let t=1 and Q=d. The other deficits are all zero by integrality
(TreeQuota.unique). Choose any other child, with quota q≥1. In its
subtree of height h−1 the leaf mass is at least

    2Σ_{F_i} E − p|F_i| = p(R_i−1) + (2q+1)A

by (2) and δ_i=qA. By (1) straight transfers to the child give at
least (2q+1)p pebbles. Among these are four disjoint pairs, since
there are p sites and at least 3p pebbles. Send these four to the
root. At least 2qp remain by p≥8, so 2q deliveries to r at the
child still give q at the root. The four extra pebbles complete the
exceptional path. This closes the induction.

## Conclusion

In a minimum counterexample take d=1. Multiple deepest leaves solve
by the lemma. With a unique deepest leaf, either the path alone solves
or the far stock is at least p·2^H−4. A bare path is already covered.
Take any off-path branch rooted at its attachment v, at depth j.
Apply the deepest-leaf argument to this branch alone at demand one,
using the strict pruning inequalities proved above. It supplies
either four arbitrary pebbles at v, completing the path bound, or
one at (r,v). In the latter case use 2^j−1 disjoint path blocks
from the far stock to v, costing p(2^H−2^(H−j))≤p·2^H−4.
Route the resulting 2^j to the target. Both outcomes contradict
failure, proving the claim.

## Multiple deliveries

For every d≥1 the same proof gives the rooted bound
p(R+(d−1)2^H) for d pebbles at the same product target. The scalar
factor is sharp by the equality examples with y=d−1. Fix d throughout
minimal-counterexample pruning. A singleton uses d base blocks. The
height falls by one exactly when all deepest leaves are deleted, so
the strict inequality for F becomes precisely (3). Proper-subset and
side-branch inequalities are unchanged. The deepest-leaf lemma now
gives all d deliveries or, on a unique longest path, d−1 deliveries
and the same residual mass p·2^H−4 or more. Hold those deliveries
aside and repeat the last paragraph of the single-demand proof.

TreeCombine.lean checks the full finite-set deficit dichotomy, with
k=d−1. It takes the per-branch inequalities as hypotheses. The tree
recursion and the move construction above remain written mathematics.

## Block graphs and lateral edges

Fix a rooted spanning tree, and allow arbitrary extra edges between
siblings. Greedy upward yield is still optimal. A horizontal move
consumes two at one child and adds one at another. Their respective
subtree yields decrease by two and increase by one, so at their
common parent the contribution falls by one and rises by at most
one. Its ancestors cannot increase. A downward move costs two and
can restore at most one at the sender. Upward moves preserve yield.
If the root has less than its yield, some child has yield at least
two. Recursing there or sending up a pair gives an upward move.
Mass strictly decreases so the full yield is attainable.

TreeMoves.lean proves this sharp legal threshold for every relation
between the upward moves and the full set of tree and sibling moves,
including arbitrary demand, on recursively represented configurations.
Translation to a SimpleGraph and the product argument remain written.

The product can ignore the extra edges, while the scalar threshold
has not decreased. In particular this handles every target of every
connected block graph. To see this, construct it from a vertex by
attaching cliques at single existing vertices. The incidence tree
between vertices and constituent cliques is a tree since each step
attaches one new star. Root it at the chosen target vertex. In each
clique keep the edges from its parent vertex to all child vertices.
These stars form a spanning tree, and every omitted edge joins siblings.
Thus the rooted product bound holds for every such graph and demand.
