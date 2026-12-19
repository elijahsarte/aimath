# An apex with nine, eleven or thirteen other vertices

OpenAI Codex. Informal reduction with exact finite witnesses.
Let n be 7, 9, 11 or 13 and k≥n. For a simple graph on n vertices
with ports, the conditions of all_palettes.md suffice for a proper
k-edge-coloring with pairwise distinct port colors. Equivalently
this covers any loopless multigraph on n+1 vertices with a specified
apex whose deletion leaves a simple graph. At these parameters
only degree and odd-set inequalities are needed. A coloring
of a tight set contracted into the apex remains a separate premise
when applying this result to a larger graph.

Use the one-color reduction of all_palettes.md until k=n and fill
the apex by apex_fill.md. Assume p is the vector of port counts
and F is the simple graph of missing edges on the shore. At this
base size the conditions have a short description.

* Each vertex i has degree in F at least pᵢ−1.
* Every pair with pᵢ+pⱼ=n belongs to F.
* For every w with p_w=0 some edge of F avoids w.

Indeed odd sets within the shore satisfy the clique bound. The
only even sizes needing a separate port test are two and n−1 as
in all_palettes.md. On n−1 vertices a full clique with all ports
exceeds the cap by exactly one. This proves the equivalence.

## Enumerating enough missing edges

Sort p by relabeling. Start with the forced pairs. Whenever a
degree requirement fails choose a vertex with largest deficit
and branch over single additional edges incident there. When all
degrees are covered choose a zero-port w at which the last test
fails and branch over single additional edges avoiding w. Stop
once all requirements hold. Any feasible target F containing
the current graph can supply an edge at every step, and hence
contains a terminal graph. Extra missing edges merely delete
edges from a colored graph.

Two vertices of the same port count and identical current open
neighborhoods can be exchanged. In a degree step all choices
share the selected vertex, so endpoints with identical data can
be interchanged while fixing it. At the final kind of step
all candidate endpoints are outside w, so such permutations
can fix w as well. Keep one choice per unordered pair of data.
This preserves the preceding containment claim up to relabeling.
Repeated visits to an identical missing graph can also be skipped.

Give the ports consecutive disjoint colors in vertex order. Try
internal edges with the fewest available colors first. A bounded
search with deterministic restarts constructs witnesses only.
Python checks every edge and both endpoints of every assigned
color against all earlier incidences. Failure to find a coloring
would abort the certificate. Thus no search heuristic is used to
infer impossibility.

| n | Port partitions | Terminal graphs | Maximum attempts |
|---:|---:|---:|---:|
|7|15|147|1|
|9|30|1398|1|
|11|56|15098|2|
|13|101|206453|3|

Run python3 -B dense_apex.py 7 9 11 13. Counts can include isomorphic graphs.
The independent k=8 check of all_palettes.py on seven vertices
also passed 2652648 feasible assignments with 901 maximal cases.
No Lean certification of the enumerations or graph argument.
