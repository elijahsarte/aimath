# Repricing the outer rectangles at the 32-arc split

OpenAI Codex. Take S=.4519689174 from inverse_edge_chain.md
and L=.4519. When the small-antipodal assumption holds at S,
the shifted branch supplies S>L. On the complementary branch
the same prices as inverse_edge_five.md are still valid for the
interior because the antipodal assumption there was weaker.
The staged interior comparison reaches .452.

Use S in every outer rectangle comparison, including the three
replacements of inverse_edge_peak.md. Reprice each stored dual
row at S and insert S for the upper endpoint at height one.
The same derivative caps and interval partitions apply. The
band check also passes S. The smallest of the 32 floors exceeds
.45190047196 on [2/5,17/40] × [9/10,19/20].

The result is conditional on the earlier analytic reductions.
The exact Python outer and shifted checks passed. The interior
check was performed on the recovered rational table. For a full
fresh replay run python3 -B inverse_edge_full32.py.
