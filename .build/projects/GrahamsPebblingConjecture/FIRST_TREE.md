# Restoring the odd condition after one tree factor

Fix any of the three eight-vertex or nineteen nine-vertex representatives,
a base root r, and p its order. Take any tree T with at least one edge
rooted at t. Then G □ T at (r,t) has the odd condition at pR(T).
This is a written deduction from the computational premises below.

* The base threshold is p. Every base stock with E>p which cannot
  deliver two internally is a listed core of E=p+1, four pairs and
  mass p+5. This uses the odd-core computations and the internal
  extension checks first_tree.py and prism_nine.py.
* Each core can make an opposite-layer delivery given any two
  opposite-layer helpers by star_prism.py and nine_star.py.
* The two-layer prism has the odd condition at 2p by prism_square.py
  or prism_nine.py. The latter reduction is detailed in PRISM_ODD.md.

Use the notation of ODD_TREE.md. Induct on the order of T, allowing
only nontrivial trees. Call branch i heavy if its ceiling mass exceeds
p(R_i−1+M_i). Suppose

    e + Σ E(C_i) > p + Σ p(R_i−1+M_i).

First suppose e>p. If two cannot be obtained internally at the root,
the root stock is a core. Then e=p+1, so some branch has ceiling
mass at least its budget. Its ordinary mass is at least this much
as well. By (1) of TREE_PRODUCT.md, straight transfers give at least
p pebbles at its child layer. A pair supplies a single at the root
layer and hence activates two internally. Otherwise the child layer
is full. Send one pair of the root core to the child, use a simple
path of occupied vertices there to reach r with two, then send one
back at r. At least p original root pebbles remain for the second.

Now e≤p and there is a heavy branch. If only one is heavy and it
is a leaf, its ceiling mass plus e exceeds 2p, so the prism solves.
If it is the only heavy branch and non-leaf, perform the δ=p−e
extractions of ODD_TREE.md. Scalar columns use the scalar odd
condition. The unused stock exceeds pR_i in ceiling mass, giving
two at the child by induction. This pays one at the root and the
extracted pairs pay the other via base sufficiency.

If two or more are heavy, two non-leaf branches suffice directly.
With one non-leaf and a heavy leaf, first extract two pairs at
the child of the non-leaf branch. This costs at most 2M_i in
ceiling units, covered by p(M_i−1) since M_i≥2. The non-leaf
still pays one by induction. The two helpers activate the leaf
if it cannot pay one by itself.

Finally suppose every heavy branch is a leaf. If two pay directly
we are done. With at least three heavy leaves and fewer than two
direct payments there is a core. Use its four pairs to send two
helpers each for two other heavy leaves. With exactly two heavy
leaves their ceiling masses plus e exceed 3p. If both require
help, both are cores and e≥p−1, enough for four helpers. If only
one requires help it is a core, and two root pebbles suffice.
When fewer are present, e≤1 and the other leaf has E≥2p−1.
Take two of its at least p−1 pairs as helpers. The remaining
E≥2p−3>p+1 guarantees two internally for its own payment.
This exhausts the cases, including trees of height one.

By TREE_PRODUCT.md the ordinary rooted bound pR(T) also holds.
Ignoring sibling edges extends both results to all connected block
graphs of order at least two. Applying ODD_TREE.md thereafter gives
the product bound and the odd condition at the product threshold
for the base times any nonempty sequence of nontrivial block graphs.
The deduction passes to spanning supergraphs of the base, covering
the catalogued families. The threshold is a sufficient bound and
need not equal the intermediate product's pebbling number.
