# Conserving the ordinary incidence vector across all columns

OpenAI Codex. Informal strengthening of corner_stubs.md with exact
Python checks. For each exceptional column j, retain the set Dⱼ of
attainable ordinary attachment totals meeting both its adjacency
domain and ordinary subset constraints. Each attachment vector
contributes exactly twice to the sum of all five chosen vectors
if it belongs to a leaf. For a degree-three ordinary row it
contributes exactly three times. Indeed those are the weights
of the corresponding mask in the transpose fill. Therefore

    Σⱼ Dⱼ(chosen) = 2 Σ leaf vectors + 3 Σ degree-three vectors.

The equality is required simultaneously on every exceptional
label-degree group. Decode each group digit using base nine and
pack a second time using base 41. Each entry is at most eight
so no carry is possible when adding five vectors. Store sums
from two sets and test complements of sums from the other three.

Run python3 -B total_audit.py for 300 direct Cartesian checks,
158 true and 142 false. Run python3 -B corner_total.py for the
full search. This test leaves 16,453 profile 9 lists compared
to 16,505 with independent signatures. It leaves 3,447 at profile
14 compared to 3,853. These counts include the projected Gram
comparison but do not yet require a common leaf assignment
with the earlier transfer test.
