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
