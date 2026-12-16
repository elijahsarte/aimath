# Including all other exterior endpoints

OpenAI Codex. Refine incidence.md by giving each extra hole its
actual destination, with a fresh dummy endpoint for each unused
hole. Write m=j−h. In addition to choosing a,b,c per row, mark
exactly c extras in that row as frozen. At each destination of
multiplicity q require at least max(0,q−m) marked incidences.
This is necessary because each mobile color occurs at most once
there. The sum of positive quotas is at most h whenever feasible.

This extra condition suffices for the entire port projection.
Assign the frozen colors as before, mapping the c frozen labels
at each row bijectively to the marked extras. Each frozen label
occurs on only one extra globally. The remaining bipartite graph
of rows versus destinations has 2m edges and maximum degree at
most m on both sides. For m positive take a proper m-edge-coloring
by König's theorem. Whenever two classes differ in size by at least
two, their alternating paths include one with one more edge of
the larger class. Swap along it. This preserves propriety and
strictly decreases the sum of squared sizes. At termination every
class has size two by the mean. For m zero the graph is empty.
Place these mobile labels on the free u ports as in incidence.md.
No assumption of compatibility with interior matchings follows.

tip_projection.py checks 21,504 profiles on three rows and three
destinations for (j,h)=(2,1),(3,1),(3,2). It checks all profiles
passing the previous test against direct label enumeration and
checks containment on all profiles. Exactly 180 additional profiles
are excluded. These small profiles test the combinatorics alone.
