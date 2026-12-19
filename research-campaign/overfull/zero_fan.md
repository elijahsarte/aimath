# Coloring an odd shore with at least its order in colors

OpenAI Codex. Informal theorem using the earlier core results and
their finite checks. Let n≥7 be odd. A loopless multigraph on n tips
and one apex x, simple after deleting x, has a k-edge-coloring for
k≥n if and only if the degree and odd-set inequalities hold. Thus
ports can be given distinct colors. This removes the restriction on
the number of internal nonedges in zero_split.md.

Use all_palettes.md and apex_fill.md to reduce to k=n and n ports.
For n=7,9 invoke dense_apex.md. Assume n≥11. We will add
temporary edges, even parallel ones away from the apex, to make the
balance and parity argument work. We color these edges separately
after coloring the simple shore core.

## A sufficient augmentation

Work in a feasible enlargement by simple tip edges. Partition the
tips into h vertices A and a clique B of size r≥1. Use either

* C=0 ports on B and D omitted cross pairs, at most one per B tip, or
* D=0 and C ports on B at distinct vertices.

Let f count missing pairs inside A. Suppose we can insert enough
temporary edges within A to leave F≤r−C as the adjusted value of f
(subtract one per edge). Require maximum degree at most n, counting
even the edges to B. Each insertion must have a zero-port endpoint v
at which the total number aᵥ of incident temporary edges satisfies

    D+aᵥ < 2r.

Color A and x before insertions by gap_one.md at r=1 and
private_marks.md at r≥2. The hypotheses follow by restriction.
Insert the temporary edges in any order. Suppose an edge vu fails.
Use the maximal fan from fan.md centered at v, starting at u.
Even with parallel edges the proof applies unchanged. Each new leaf
has a specified joining edge and pointer, and all leaves are distinct.
The alternating path interchanges and pointer shifts use just these
joining edges at v. No leaf is x.

For l leaves the disjoint missing sets have total size at least
lr−D+1. Indeed each leaf i must reserve degree for r−Dᵢ cross
edges, with sum of the Dᵢ at most D, and u misses one extra color.
By maximality all those colors occur at v on edges to the leaves.
There are at most l−1+aᵥ such colored edges by original simplicity
and the one uncolored edge. Also l≥2 since no color missing at u
can occur on vu. Thus

    D+aᵥ ≥ l(r−1)+2 ≥ 2r,

a contradiction. This proves colorability after all insertions.

Balance the color classes by alternating paths as in zero_split.md.
The augmented core has e=binom(h,2)+n−C−F edges, hence

    2e−n(h+1−r) = r(r+1)−2(C+F) ≥ 0.

Each color has at least (h+1−r)/2 edges since that bound is integral.
Assign distinct free colors to all required stubs at each core vertex
including x. With Lᵢ stubs, eᵢ edges and uᵢ unused vertices in color i,

    Lᵢ + uᵢ = h+1−2eᵢ ≤ r,     r−Lᵢ ≡ uᵢ mod 2,
    Σuᵢ = n(h+1)−2e−(hr−D+C) = 2F+C+D−r ≤ r−C+D,
    Σ(r−Lᵢ) = r²−C+D.

Hence at least binom(r,2) loops fit after rounding down to pairs.
Use the integral splitting of private_marks.md when C=0, or
detachment.md when D=0. Permute B to place the omissions or ports.
Delete the temporary and added edges. Parallel copies may be labeled
throughout, so deletion causes no ambiguity.

## Choosing edges

Write z for the number of zero tips. If z=0 use the cyclic coloring
in matching_blocks.md. Otherwise each positive tip marks pᵢ−1
distinct nonneighbors, where pᵢ counts its ports. There are z marks.
For support of size two ensure the two positives form a marked pair.
They are nonadjacent by the triangle bound and at least one can mark.
For support of size one every pair meeting that tip is marked.

First suppose no zero meets every marked pair. Keep only marked
nonedges. This enlargement is feasible by dense_apex.md. Put in B
the zeros marked at most once. Let W count the remaining zeros, D
the singly marked zeros, M the pairs marked in both directions. Then

    r=z−W ≥ W+D,     f=z−D−M,     f−r=W−D−M.

If f≤r we are done without insertion. Otherwise insert L=f−r edges.
When W≥2 use L edges of a cycle on these W zeros, allowing two
parallel edges for W=2. Each such vertex has degree slack at least
three, and D+2<2r. When W=1 we have D=M=0 and L=1. Some marked
pair avoids the repeated zero w, so is between positive tips. Its
receiver has degree slack at least one, since this mark is additional
to all its own marked nonedges. Join w to the receiver. Again the
fan bound holds.

## All marks meet one zero

Say the zero is w. Each mark has a different sender, a double tip,
so there are z doubles and n−2z singles. Keep the z marked nonedges
and one further missing pair ab avoiding w, guaranteed by the
odd-set test on x and the tips other than w. This is feasible since
the star and ab have no common zero and two tips carry at most four
ports.

Take A to consist of the doubles, w, a and b. All cross edges are
present. Put s equal to the number of zeros among a,b. Then

    r≥n−z−3≥3,    r−C=z−1−s,    f=z+1.

For each endpoint of ab insert one edge to w if positive and two
if zero. These are precisely its units of slack. At w the slack
z+1 suffices for 2+s edges since the zeros include w and those s
endpoints. Now F=r−C and a_w≤4<2r. This finishes the proof.

The result colors the contracted exterior of a tight odd set
leaving exactly k tips for odd k≥7. Interior coloring is still
required. It does not resolve general exteriors or the case with
no proper tight odd set.

Run python3 -B zero_fan.py. On the 15098 representatives for
n=11 the script checks the chosen temporary edges and degrees,
the fan hypotheses, and the final balance and loop budgets.
There are 13900 plain splits, 1034 cycle and 148 one-receiver
augmentations, 15 exceptional stars and one cyclic instance.
It also checks 225 explicit star inputs. ZeroFan.lean verifies
five scalar implications only. Neither the graph proof nor the
Python enumeration is formalized here.
