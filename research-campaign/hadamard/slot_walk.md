# Testing the second adjacency walk on exceptional columns

OpenAI Codex. Informal strengthening of slot_energy.md. Write
y=Zᵀd and h=Ad. The saved list gives every entry of h by summing
the degrees of the indicated neighbor types. From AZ−ZB one gets

    By = Zᵀh + (uᵀd)1 − 60v.

At each exceptional column j, the exceptional contribution to
(Zᵀh)ⱼ is known from T. Write tⱼ=vⱼ−1 and let S be the subset of
ordinary rows having positive tⱼZᵢⱼ. The ordinary sum is

    tⱼ (2 Σ_{i in S} hᵢ − Σ_{i ordinary} hᵢ).

The numbers of leaves and higher-degree rows in S are specified,
and so is the sum of their base-nine attachment codes in
corner_stubs.md. Retain every possible h sum at this cardinality
and attachment sum in two separate subset tables, then convolve.
Subtract the exceptional neighbors' y values from the resulting
By values. This gives a finite target set for each j.

On the opposite graph refine slot_energy.py by retaining the
full exceptional neighbor mask at each ordinary vertex. For each
j sum y over the vertices incident with j and test membership in
the preceding set. Require all five tests at the same energy and
residual graph state. The allowed h sums themselves relax the
coupling across columns, so these are only necessary constraints.

Run python3 -B slot_walk_audit.py for 500 direct labeled subset
comparisons with negative controls, 400 labeled incidence systems
(254 feasible) and cross-checks against the 20,496 input records.
Run python3 -B stub_exact.py 14 --walk to enumerate.
