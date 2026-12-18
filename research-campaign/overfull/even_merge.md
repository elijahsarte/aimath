# Eliminating fourteen order-fourteen quintic profiles

OpenAI Codex. Informal conditional reduction. Work in a smallest
counterexample at palette five of order fourteen, subject to the
earlier Vizing premises and the smaller-order conclusion. Use the
critical support and the two-edge-cut deduction in R15. Write D
for total deficiency. If D≥10 and there is a vertex of degree two,
no profile in the R44 list can occur.

In the list a second vertex of degree at most three exists in
these cases. Identify the degree-two vertex and this second vertex.
They are nonadjacent and have no common neighbor by Vizing adjacency
since each neighbor of a degree-two vertex is major with four other
major neighbors. Thus the identification of R36 is simple and any
coloring lifts. The smaller graph must have a strict overfull set
containing the merged vertex. Its preimage A has even size at least
eight by simplicity, and B outside A has even size at most six.

If d counts the deficiency on A and c the cut, handshake and strict
excess give d+c≤8 while d≥5. Thus A is proper. Bridgelessness gives
c≥2, and a two-cut would have a saturated side by R15. Neither side
is saturated since d≥5 and D≥10. Consequently c=3,d=5. Both selected
vertices exhaust d and have degrees two and three. All remaining
low vertices lie in B and have degrees three or four, choosing the
second vertex of minimum remaining degree. By the list D is 10 or
12. If l vertices in B are low and t of these have degree three,
l+t is 5 or 7, so l≥3. The side B has four or six vertices.

Let h count low-low edges there. Vizing adjacency gives 2h≤2l−t.
No two degree-three vertices are adjacent. If l=3 then t=2,
and the lone four cannot have two degree-three neighbors since
it needs three major neighbors. Hence h≤1. Each major meets at
most three lows, and at most two if fewer than three fours are
available. On four vertices these bounds give at most four edges,
insufficient. On six vertices add h to the major-low allowance
and a clique on the remaining majors. For l=3,4,5,6 respectively
this gives at most h+9, h+7, h+3, h. At l=4 with t≥2 use h+5.
Each bound contradicts 2e(B)=27−l−t.

EvenMerge.lean checks the arithmetic with the structural bounds as
hypotheses. even_merge.py separately uses the low graph catalog
and counts possible contacts for a major in B. It tests every
complementary low subset with a possible cut of at least three,
including sides smaller than six. This reduces 34 profiles to 20
under the stated premises, without asserting that all remaining
profiles are realizable.
