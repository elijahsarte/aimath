# Requiring the same norm in a paired ordinary graph

OpenAI Codex. Informal refinement of slot_paired.md. Instead of
allowing the A sign margins and edge product to come from different
graphs, restrict every candidate second-walk norm T from slot_norm.md
to a graph realizing the joint assignment. Its required edge product
is

    (T − 24 Σ hᵢ² + (Σ hᵢ)²) / 8.

Require integrality and deduct the products on the prescribed
exceptional subgraph. When ordinary site i takes an exceptional
neighbor j charge hᵢhⱼ. During ordinary graph construction charge
all products incident with the site being deleted. The final residual
must vanish. As a bound, each remaining vertex can choose the lowest
or highest available h values of its required number of distinct
neighbors. Summing these bounds weighted by its own h bounds twice
the residual edge product, since h is nonnegative and each edge is
counted twice. Only the surviving values of T may be used in the B
solver. Both graphs still need not come from a common sign matrix.

Run python3 -B slot_paired_norm_audit.py. Of 1,362 weighted cases
612 are feasible and 750 infeasible by exhaustive labeled comparison.
In 184 rejections the margin vectors and the price separately have
realizations of the same degree sequence. The audit also tests 600
norm decompositions with nonintegral controls and 15 prices through
the joint assignment. Run python3 -B stub_exact.py 14 --paired-norm
--signed for profile verification.
