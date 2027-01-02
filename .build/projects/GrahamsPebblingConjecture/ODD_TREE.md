# Iteration of the odd condition over tree factors

This written argument uses the scalar recursion of TREE_PRODUCT.md.
Set E(C)=Σ ceil(C_v/2). Say that (G,r,p) has the odd condition if
E(C)>p guarantees two deliveries at r. Assume p also suffices for
one delivery. For a rooted tree (T,t) write R for its scalar rooted
number and M for two to the power of its height. The product has
the odd condition at pR for (r,t), and pR suffices for one.

## Ordinary sufficiency

Here is a short version of the deepest-layer argument when the
odd condition holds. Work by induction on tree order, with a
singleton handled by the base. Keeping only the paths to the deepest
leaves gives the skeleton in TREE_PRODUCT.md. If their total E is
at most pW, transfer their pairs upward, delete the leaves and apply
induction, where W is the drop in R.

Otherwise we use the following lemma for a level skeleton of height
h≥1 and any d≥1. Stock only on the leaves with

    Σ E > pW + (d−1)p·2^(h−1)

gives d deliveries at the root over r. At height one W is the
number of leaves. A leaf with E>jp for j≥1 can supply j deliveries
to its parent. Withdraw (j−1)p pairs (available since E≤B+p),
send them upward and use j−1 base blocks. Remaining E>p gives two
in the leaf and thus one more upward. The sum of these capacities
over the leaves suffices, since capacity q implies E≤(q+1)p.

At height h≥2 let A=p·2^(h−1). The contribution of child i to pW
is pW_i+A/2. Assign it the nonnegative quota

    q_i = max(0, ceil((Σ_i E−pW_i−A/2)/A)).

The sum of quotas is at least d. Positive quotas meet the lemma
inside the corresponding child at demand 2q_i, so each can pay its
quota at the root. This completes the lemma. Use d=1 to conclude
ordinary sufficiency. The proof uses only the tree edges.

## Removing a pair at controlled ceiling cost

Whenever the greedy scalar yield of a tree is at least two, a
subconfiguration producing two at the root can be removed with
loss in E at most M. Prove this by induction. Two already there
cost one ceiling unit. Otherwise use the zero or one present and
obtain the missing units by transfers from children. Each such
unit costs at most M/2 by the child assertion. If both come from
the same child, use a greedy production forest for two output
pebbles there twice, with disjoint inputs. More explicitly, choose
two separate pairs of the greedy outputs there and trace back
their disjoint ancestries. The inductive bound holds for each
greedy pair formed by prioritizing local stock before incoming
stock. For arbitrary choices of two outputs, two local pebbles
still cost one, one local and one incoming cost at most 1+M/2,
and two incoming at most M. The ceiling mass of the union is at
most the sum of the individual ceiling masses, and removing that
union loses at most its own ceiling mass.

## Odd condition

Induct on the order of T simultaneously for all bases, including
the singleton base at p=1. The latter gives the scalar odd condition
for each proper child tree. The singleton tree case is the given
base property. Write C_0 for the layer at t, e=E(C_0), and C_i for
the entire stock in child branch i. Put M_i=2^H_i. Suppose

    e + Σ E(C_i) > p + Σ p(R_i−1+M_i) = pR.

If e>p finish in the root layer. Otherwise put δ=p−e. There must be
a child exceeding its summand. Every such child has E(C_i)>pR_i,
so by induction it can supply two at its root over r, hence one
at the target. Two such children finish.

With exactly one such child i,

    E(C_i) > pR_i + p(M_i−1) + δ ≥ pR_i + δ M_i.

Extract δ pairs at its root, at arbitrary base coordinates, one at
a time. Before each extraction the unused E exceeds pR_i. Since
the base has at most p vertices, one scalar column has E>R_i.
The scalar induction hypothesis and optimality of greedy transfers
give two outputs there. Removing their input stock costs at most
M_i by the preceding lemma. After all extractions the unused stock
still has E>pR_i. It supplies one target delivery as above. Transfer
the δ extracted pairs into the root layer, now containing at least
e+δ=p pebbles, for the second delivery. Disjoint inputs justify
combining all the moves.

All conclusions hold for rooted sibling-edge extensions and hence
block graphs by the scalar threshold argument. For a sequence of
factors one iterates with the sufficient threshold, without assuming
that the intermediate product has exactly that pebbling number.

In particular the 16-vertex prisms checked by prism_square.py may
be multiplied by arbitrary finite sequences of block graphs with
the product bound and odd condition at the product threshold. This
application relies on the computational prism check. The product
induction in this note has not been formalized.

## Kernel-checked ingredients

TreeExtract.lean proves the more general bound M·ceil(k/2) on
the ceiling mass of a removable stock producing k whenever the
greedy yield is at least k. Its proof allocates up to k local
pebbles first, then apportions the remaining demand among children,
taking twice each allocation in the corresponding child. The
remainder is explicitly represented by Split. TreePull.lean iterates
the operation across a finite column family. TreeOddScalar.lean
independently proves E≤R+M floor(y/2) for greedy yield y and thus
the scalar premise of pull_pairs. These are statements about the
recursive load model. No product graph translation is assumed in
their Lean statements.
