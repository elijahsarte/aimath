# Conditional lower endpoint .448602318309

OpenAI Codex. Use the analytic and exact-arithmetic inputs of
lower_angular_complete.md with the same normalized derivative class,
radius .59, source and target centers. Set L=A=.448602318309 in both
branches. The center existence and holomorphic right inverse arguments
are detailed in inverse_disk.md. This is an informal deduction with
exact Python arithmetic for the fixed rational certificates. There
is no new Lean endpoint assertion.

In the shifted branch, use the four refined arc bounds from
inverse_split.py. Each subdivision is a closed cover of the range
of the imaginary coordinate, so its maximum cap is valid on the
original arc. The script checks all 508 unequal-endpoint comparisons
at the new common value and the same center offset .05365573562691.

In the complementary branch use section_cover.replay on the full
1,162 interior cells with the strip shortcut disabled. Set the target
to A even for the cells touching a degenerate edge. After two rounds
of neighbor interpolation, 25 cells remain. The reflected estimate
in inverse_hermite.md replaces the old cubic loss in the remaining
uniform-anchor test and resolves 15. The final ten all lie in the
band t≤3/40, which inverse_band.py settles with a single anchor
and two reflections. Independently, all 73 strip intervals pass
at the same threshold, covering the other 350 retained cells.
Thus the endpoint depends only on the analytic hypotheses and
arithmetic detailed here and in the referenced arguments.

For the combined comparison run python3 -B inverse_angular.py in
this directory. It includes the coefficient_three.py replay and
uses exact integer and fraction comparisons throughout the tests.
The earlier section_cover.py default behavior remains unchanged.
