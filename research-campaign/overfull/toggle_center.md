# The center of many relevant cuts is itself relevant

OpenAI Codex. Work under the critical-star hypotheses of close_cuts.md.
Suppose a set T has r≥3 distinct vertex toggles giving relevant cuts.
Then T is also relevant and its interior cut has size C at most 2j+7.
More generally

    (r−2)C ≤ r+2j+2 floor(r²/4).

For a toggled vertex v write q_v for the number of incident edges
crossing T, and D(v)=k−deg_{G[S]}(v). Its toggle has cut size
C+k−D(v)−2q_v≤k−1. Thus C+1≤D(v)+2q_v. Over the r vertices,
D sums to at most 2r+2j by the local deficiency bound in close_cuts.md.
The sum of q_v is at most C plus the number of crossing edges with
both endpoints toggled. The latter is at most floor(r²/4) by simplicity
and the bipartition of the cut. Summing proves the inequality.
Apply it to any three toggles to get C≤2j+7<k.

Neither shore of T can have size zero or one, since toggling such a
shore gives a cut with a shore of size at most two. Relevant cuts
have both shores of size at least ten. Hence T is relevant.
In particular the one-toggle representation of five or more relevant
cuts from close_cuts.md has a unique center which is one of the cuts.
Uniqueness follows because two distinct centers have at most two
sets in the intersection of their radius-one balls. Orientations
are consistent up to simultaneous complementation since |S|≥20.

ToggleCenter.lean checks the arithmetic of the three-toggle bound.
The graph reduction and uniqueness proof are informal. The new bound
limits the center split counts used in star_cuts.md after subtracting
the ordinary and frozen contributions.
