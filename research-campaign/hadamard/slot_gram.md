# Both off-diagonal Gram identities on shared edges

OpenAI Codex. Informal extension of slot_ternary.md beyond the
projections in slot_quadratic.md. Use the same W,Y,X,G,H notation.
At each ordinary row pair i,j, impose modulo three

    1 + (YYᵀ)ᵢⱼ + Σₖ Wᵢₖ Wⱼₖ = 4 Gᵢⱼ.

Use the corresponding transpose equation with X,H on every column
pair. Each product on the left belongs to a single sign option of
the opposite axis. Consequently it can be appended as a coefficient
in that option's packed field vector. Charge the fixed term once
at an arbitrary site of the opposite axis. The right side uses the
same edge variable that enforces the neighbor attributes. The
coefficient four is one in this field. If reciprocal propagation
excludes an edge then no variable is introduced. The argument for
the dual Gram still uses the nonsingularity hypothesis of slot_arc.md.

Fix an option and relax the other sign choices to affine combinations,
as before. In any actual solution the same edge coefficients jointly
attain the neighbor sum and the corresponding pair product equations.
The expanded span therefore still contains every feasible choice.
This retains every off-diagonal pair rather than just projected sums.

Run python3 -B slot_gram_audit.py. All 4,094 short vector product
codes agree with direct multiplication. The two raw systems passed
300 direct integral Gram controls, including 20 of central order 18.
All 300 degree perturbations failed, with 198 passing the ternary
test alone. The controls allow signed adjacency entries. These are
algebra checks and make no claim about additional rejections over
the whole earlier search. Use python3 -B stub_exact.py 14 --gram
--signed for the combined filter.
