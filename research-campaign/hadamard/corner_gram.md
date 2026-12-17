# Fixing five columns before the centered Gram test

OpenAI Codex. Informal argument and exact Python checks. Use the
paired corner enumeration with profiles 9 and 14, where all 18
ordinary rows have degrees one and three. Let P consist of the
five exceptional unit vectors and the two indicators of ordinary
degree classes. G=PᵀRP is known from the graph induced on the
exceptional rows, their numbers of leaf neighbors and the number
of leaf-leaf edges in the saved neighbor list. Set z=Pᵀr.

Let T be the five exceptional columns of PᵀZ. Its top five rows
are fixed by the signed corner. The remaining two entries per
column are fixed as well, even without knowing the individual
ordinary signs. Their sum follows from the column sum 4vⱼ−1.
Their weighted sum with weights one and three follows from

    (Zᵀd)ⱼ = 1 + 23tⱼ + 3bⱼ + 4(Bt)ⱼ

after subtracting exceptional contributions. Only the exceptional
induced B matters since t vanishes off these five sites.

Write w=z−T1. The remaining 18 projected columns must sum to w
and have outer products summing to G−TTᵀ. Consequently

    18(G−TTᵀ)−wwᵀ ≥ 0.

Test this by symmetric elimination. A negative pivot excludes.
For a zero pivot every remaining entry in the same row must be
zero by its two-by-two principal minors. At positive pivots take
the Schur complement multiplied by the pivot.

Run python3 -B gram_audit.py for comparison with all principal
minors on 4,096 three-by-three matrices and checks of the leaf
and degree-three sums directly from the first and last paired
fills in each nonempty one of the 145 test families. Run
python3 -B corner_gram.py for the full test. Profile 14 retains
3,871 lists, and profile 9 retains 16,539 out of 16,540. Its
single rejection is distinct from the 69 in corner_leaves.py.
This gives at most 16,470 lists before requiring a common witness
for the two tests.
