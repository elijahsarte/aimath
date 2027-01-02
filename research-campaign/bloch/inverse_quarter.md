# Joint conditional comparison at 9/20

OpenAI Codex. Assume the analytic reductions and coefficient bounds
of lower_angular_complete.md, the stationarity reduction in
inverse_stationary.md and the geometric inversion proof of
inverse_disk.md. Take the antipodal threshold and the target both
equal to 9/20. This is a conditional mathematical deduction with
rational arithmetic, without a Lean endpoint proof.

In the small-antipodal case the comparison of inverse_bisect.md
applies, using the refined dual at index 246 and offset .025.
This is the 24-arc test of inverse_quarter.py.

In the other case, use the same 1,512 angular cells as in the
.4497 proof. First the price from inverse_anchor.py covers the
entire band t≤3/40. The fourteen-point grid consisting of the
old three and eleven new prices from inverse_closure.md now gives
ten certified horizontal intervals covering [3/40,7/20] × [.95,1].
Remove cells contained in those regions. This leaves 33 strip
cells and 876 interior cells. The successive ordinary, conditional,
strengthened and two neighbor comparisons leave 416,416,251,54,27
interior cells respectively. All 33 strip cells and 23 of the
27 interior cells lie in [7/20,17/40] × [.9,1]. This rectangle
is covered by inverse_midline.py using the coherent second-derivative
estimate of inverse_moment_cap.md on [.95,1] and the separate
horizontal and vertical interpolations on [.9,.95].

The final four cells are exactly

    [j/80,(j+1)/80] × [.9,.95], j=7,8,9,10.

Improve the four prices at (j/40,.9) for j=3,4,5,6 using four
rounds of exchange as in inverse_scatter.md. Reproduce the numerical
proposal with inverse_lowline.propose. It uses a trial level .45025.
Only the saved rational constraints in inverse_lowline.json enter
the proof. They are repriced at 9/20. Interpolate horizontally on
each of the three intervals with these endpoints and independently
on the line v=.95 using the earlier inverse_subarc.json records.
Vertical interpolation over [.9,.95] using the moving rotation bound
gives lower bounds greater than .45064, .45093, .45119, respectively.
This proves the requisite comparison over [3/40,3/20] × [.9,.95].

Together the two branches give the conditional endpoint 9/20.
To reproduce the fixed arithmetic run python3 -B inverse_quarter_cover.py
in this directory. It includes the shifted, angular, strip and residual
checks. The individual rectangle calculations can also be run with
python3 -B inverse_midline.py and python3 -B inverse_lowline.py. The
earlier coefficient and normalization inputs are still required.
Neither the new threshold nor the analytic deductions are promoted
to the repository's formal endpoint.
