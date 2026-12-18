# Roots of degree at most nine

OpenAI Codex. Informal theorem. Suppose n suffices on an n-vertex
graph, r has eccentricity at most three and every far vertex with
a single gateway has five internally disjoint paths to r of length
at most four. Then **degree at most nine at r suffices** for the
prism bound at r without further conditions. Degree ten suffices
if every two nonflexible unique sources with different own exits
and disjoint lists are within six far-layer steps. Use the full
exit lists of relay_matching.md.

Indeed perform the selection and matching of relay_matching.md
through the exclusion of exceptional offers. A remaining source
has at least four distinct listed exits. At most one of its five
paths visits its original gateway, and each other path starts
horizontally to a far neighbor then descends via a listed gateway.
The four last neighbors are distinct by path disjointness.
None is exceptional. As E≥H+2, two disjoint lists require
degree at least 8+E≥10. Thus through degree nine the anchor
argument always works.

At degree ten such a pair x,z forces E=2, H=0 and two four-element
lists partitioning all remaining exits. By distant_pair.md the
two sources account for eight disjoint holes besides r and the
exceptional exits. Thus h≥11. All far sites have spares. A path
of length L≤6 between them supplies a transfer to the emitter at
z, giving cost 8+L−s with s its initial stock. If s=0 that emitter
is another hole, because its only exit is exceptional and no listed
gateway has such an exit. Hence h≥12 in this case, also sufficient.

The same argument for general degree pays for any occupied path
of length at most 6+2H between the disjoint pair, since h≥9+E+H
and the same extra hole is available.

ExitThreshold.lean proves the finite set and numerical steps with
the displayed hypotheses. Exact exit_threshold.py checks all pairs
of lists with two designated exits excluded through degree ten.
The 70 ordered disjoint pairs at ten are complementary four-sets.
They are obstructions to this counting argument only. The graph
proof and the earlier short-hole cases remain informal.
