# Graham product inequality

The working checkout is /workspaces/graham-research on research/graham-codex.
Remote c42f6fed832f48f726a80f1b413520108bcf2293 contains the recovered
checkpoint through PentagonClosed.lean. See the project RESEARCH.md and
PENTAGON.md under .build/projects/GrahamsPebblingConjecture.

The unrestricted product inequality is open here. The clique reduction
and the three original Lemke clique proofs are in the recovered record.
For a pentagon factor, the ordinary and odd thresholds are propagated
together under the rooted base and odd delivery assumptions. The next
threshold generally exceeds 5p. The row price relaxations leave a gap,
and iteration should exploit the extra slack in the ratio of order to
threshold. PentagonIterate.lean has a passing standalone Lean axiom log.
The interrupted cumulative checks require their own fresh completion.

## Affine pentagon recurrence

GitHub research/graham-codex was independently observed at 35e24bf.
Local 5bf3963 adds PentagonAffine, PentagonLinear and PentagonTower.
Starting from ordinary rooted threshold b on n vertices, j≥1 left
pentagon factors give ordinary and odd thresholds at
4·5^j n+1−4^j(4n+1−b). Unlike the 11/2 step, this stays below four
times the new order for b≤4n. Direct pinned Lean checks passed with
standard axioms. The 36-module, 174-result base gate completed per
.proof/build-continued.log. The new 167-module frontier run excludes
these three additions. See .proof/frontier167b.log. Next improve
the small-ratio regime and combine degree savings at each step.
No exact general Graham result. Publication returned HTTP 403.
