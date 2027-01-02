# Closing the periodic missing cycles by three palettes

OpenAI Codex. Informal conclusion of cycle_repeat.md. At k=n−1
with n≥12 even, a simple shore with at least one universal tip
satisfying the degree and odd-set bounds admits a coloring with
distinct port colors whenever the total edge count reaches kn/2.
The earlier result for fewer than k missing pairs also holds.

It remains to treat a union of missing cycles off the universal
tip w, each with port counts periodically 0,1,2. In the completed
graph with extra vertex y, write P,Q,R for the tips with two,
one and zero ports to x respectively, excluding w. Each class
has size d=k/3, an odd number. The vertices x,y,w are independent.
The three classes are cliques and between every two classes the
missing pairs are a perfect matching.

Use three disjoint palettes of d colors, one per pair of classes.
In that palette join the two classes by their present pairs and
use the clique within the third. Label each class by residues
modulo d, with the paired classes labeled to give missing partners
equal labels. The labels may change completely between palettes.
Color every edge in this palette by the sum of its endpoints.
At every vertex of label i the only missing color in this palette
is 2i. Since d is odd, each color misses exactly one vertex of
each class.

Join these three missing vertices to the special vertices in the
following order, one edge in the missing color at each vertex.

| Paired classes | P | Q | R |
|---|---|---|---|
| P,Q | x | y | w |
| Q,R | x | w | y |
| R,P | w | x | y |

Thus P gets two x edges, R gets two y edges, Q gets one of
each and every vertex gets its edge to w. Every color is now
a perfect matching. Removing y proves the claim. The independent
labels are essential since the three missing matchings need not
form triangles.

Run python3 -B periodic.py. By relabeling each class, the first
two missing matchings become the identity. The third is then
an arbitrary permutation. For d=1,3,5,7 the script checks every
permutation, verifying each perfect matching and the combined
edge multiset, including parallel edges. It checked 5167
instances containing 1286613 edges in total. No Lean graph claim.
