# Another exchange sweep on the 38-arc chain

OpenAI Codex. The support estimate and grid are unchanged from
inverse_edge_long.md. At a fixed offset .0161766039 the preceding
data fail the next comparison at .4520197493
on the arc from 262 to 266 and its reflection. At .45205 the
same test also fails at 120 to 123, 124 to 127 and 266 to 267,
with their reflections.

Use each old dual with its old supplementary constraints as the
seed for four more rounds of disk exchange at .4521. Apply this to
rows 248, 62, 131, 59, 247, 64 and 61. Reindex the surviving
constraints and repeat the same 38 interval tests. Use threshold
.4520671618 and offset .0160486301. This is a single feasible
pair, without an optimality claim.

Run python3 -B inverse_edge_reprice.py. These rational arithmetic
checks concern only the shifted branch of the conditional argument.
