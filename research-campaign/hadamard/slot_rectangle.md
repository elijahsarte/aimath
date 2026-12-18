# Reconstructing the central rectangle by row products

OpenAI Codex. Informal refinement of slot_bridge.md. Keep the actual
23 positive-position bits with every ordinary row's allowed vector.
All ordinary rows have 13 positive positions. For two such rows the
dot product is four times the size of the positive intersection
minus 29. Thus intersection seven means nonadjacency, intersection
eight adjacency, and all other intersections are impossible.

Select a site with a shortest candidate list. For each candidate
row at this site, split the lists of all other sites by these two
outcomes. Select a neighbor set realizing all the required demands,
honoring every forced adjacency or nonadjacency. At a neighbor
subtract the deleted site's attributes from its demands. Charge
the edge price from slot_paired_norm.md. In contrast to ordinary
graph realization, zero-degree sites must still choose a row and
enforce nonadjacency everywhere. This recursion is exact by induction,
since the filtered list records all constraints from deleted rows
and the undecided pairs are precisely the remaining pairs.

## Consequences of a full assignment

In the order-23, 30-edge domain of paired_corner.md, a successful
rectangle gives a full sign matrix Z with ZZᵀ=24I−J+4A. Indeed
the five exceptional rows already satisfy this condition, the
ordinary row bank enforces their dot products with all ordinary
rows, and the recursion enforces the remaining products. It also
forces the column sums and a binary opposite Gram, without an
assumption of nonsingularity.

Write r=4u−1 and c=4v−1. Each is a permutation of three entries
−1, two entries 7 and eighteen entries 3, so both squared norms
are 263. By the corner and transpose masks Z(v−1)=d−3(u−1)−2.
Consequently Zc=3r+4Z(v−1)=1+4d. The squared norm of Zᵀ1 is
23+4·60=263, and its dot product with c also equals 263.
Thus Zᵀ1=c. Every column pair has product g congruent to −1
modulo four, since both positive sets have odd size. It follows
that (g+1)(g−3) is nonnegative. The sum over unordered column
pairs vanishes, since the sum of the products is the same as
on the row side by the equal norms, the sum of squares agrees
by cyclicity of trace, and the row products are −1 or 3. Hence
every g is −1 or 3. In particular ZᵀZ=24I−J+4B' with 30 edges.
This does not by itself certify a determinant threshold or unique
recovery of every guessed B edge.

Run python3 -B slot_rectangle_audit.py for 900 direct sign-product
checks of small row families. The labeled oracle takes Cartesian
products across all lists and independently computes the ordinary
degrees, margins and price. Run python3 -B stub_exact.py 14
--rectangle --signed for the integrated test. The search retains
the older projection checks. There is no claim of a completed
profile search.
