# Bit propagation from both sides of the rectangle

OpenAI Codex. Informal extension of slot_rectangle.md. Before
choosing sign rows, recover the possible sign columns as well.
For an ordinary B vertex the exceptional mask m, neighbors Q
in the exceptional subgraph and y value are already given.
Apply ordinary_bank.py in the transposed orientation with the
ordinary A vertices ordered by their transpose masks. This gives
all column tails of the right positive count and dot products
against the exceptional columns. Require the signed degree sum y
of that column. This is determined by its first five entries and
the positive counts in the degree-one and degree-three classes.

For a nonsingular successful rectangle even the chosen Q is
forced. The two actual Grams give AZ−ZB'=1vᵀ−u1ᵀ. The exceptional
columns of the same equation with the guessed B hold by the
corner constraints and the sign-row filter. Thus Z(B'−B) vanishes
in these five columns. Nonsingularity gives identical exceptional
adjacencies. The y vector computed from B also agrees because
y=1+23t+3b+4Bt and t is supported on these columns, with degrees
b fixed by the masks. Here and in the original determinant problem
the condition is necessary for a nonzero determinant.

At every intersection delete a row option whose bit cannot occur
in any current option of its column. Then do the same for the
columns. Repeat to a fixed point. No completion can lose a row
or column, by induction over deletions. Reject when a list empties.
This is only an early pruning step. Even a two-by-two rectangle
can have nonempty stable lists without a solution, by asking
both rows and the first column to be constant, and the second
column to be nonconstant.

Run python3 -B slot_arc_audit.py for direct labeled comparison
and an explicit inconsistent fixed point. Run python3 -B
stub_exact.py 14 --arc --signed to add the filter to the full
rectangle search.
