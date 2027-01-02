# Raising the conditional comparison to .4524

OpenAI Codex. Assume the analytic reductions in inverse_disk.md,
inverse_clip.md and inverse_clip_sharp.md. This combines the 55
shifted pair checks at S=.45275855 and offset .02004666, the
reflected Hermite band, the 32 exterior panels and all 828 interior
cells. The shifted branch gives S, and the 32 panels on the other
branch have minimum above .45257412. The following calculation
raises the interior lower bound to .4524.

Reconstruct the initial 991 prices from the dual records via
inverse_edge_corner.py. The first three weak counts are 399,
157 and 87. After the extra rows the counts are 100, 2, 1 and 1,
followed by the final repair. The resulting exact table has
the fingerprint in inverse_edge_452.md. Then use the previous
upgrades of inverse_clip_cells.py and inverse_clip_join.py.
At the intermediate .45234945 threshold, four comparisons using
inverse_clip_east.sweep leave 22, 3, 3 and 3 weak cells.

Their upper boundary lies at v=.9. Apply the endpoint estimates
of inverse_clip_blend.best at the shifted split S using the
improved Hermite band of inverse_clip_sharp.md. Keep the largest
available uniform price at each shared node. In sorted corner
order of those three cells make three more bridge sweeps, each
time taking the maximum of the previous price and the certified
lower estimates on both axes. The floor on these three cells
then exceeds .452736746332. Every interpolation in these steps
uses prices valid at all orientations. No estimate restricted
to minimizing contacts enters a corner or a bridge.

At .4524 the two whole-table comparisons leave 18 and zero
residuals, separated by the same bridge step at the corners of
the 18 cells. This yields the stated global comparison under
the analytic assumptions. At .45245 the counts become 11, 1,
1 and 1. The remaining cell spans [17/40,9/20] × [7/8,9/10],
and the ordinary interpolation floor is below .452412.

Run python3 -B inverse_clip_global.py from this directory for a
complete replay including the initial 991 nodes. Fingerprints
identify the tables and do not replace arithmetic verification.
The Python comparisons use exact arithmetic. The full analytic
argument remains informal.
