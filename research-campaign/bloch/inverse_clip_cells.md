# Conditional angular and shifted comparison at .45207031

OpenAI Codex. Retain the analytic assumptions of inverse_edge_full32.md
and inverse_clip.md. Split at .45275855. The small-antipodal case
uses the previously checked shifted comparison at that level.
On the complementary branch weaken the antipodal lower price to
S=.452546653705, the largest trillionth-grid value accepted by
the fixed band certificate. This avoids needing the reflected
band at the higher shifted value. All earlier price assumptions
in the .45205 sweep are weaker still.

Reprice the nine families of interior rows from inverse_edge_corner
at S. Keep maxima and run four bridge sweeps on cells below .4521,
with residual counts 25,3,3,3 before the sweeps. All 828 cells
then pass .45207031. The lowest remaining .4521 failure is on
[19/40,39/80] times [41/80,21/40]. For the exterior, retain the
32 panels with patch, half-strip and repair comparisons, also
repricing the focused and zenith witnesses at S. Reuse the updated
interior nodes on the four joined panels. All pass .45217.

Exact Python component checks passed, including a fresh 991-node
replay with the fingerprint in inverse_edge_452.md and the
separate shifted check recorded in progress.md. Run python3 -B
inverse_clip_cells.py to reproduce the components together.
The analytic implications are informal. No Lean promotion.
