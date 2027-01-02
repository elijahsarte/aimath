# Paired interpolation across two strips

OpenAI Codex. Continue inverse_slope_cover.md. With two additional
prices it is possible to cover [3/40,17/40] × [.9,1] and
[3/40,1/10] × [.8,.9] at level .4505. The reflected band and
shifted bounds remain available at this level. This comparison
does not require reusing the 17-cell residual classification for
a different threshold.

Reconstruct the prices of inverse_slope_finish.py at the new
level. Replace the old price at (2/5,.9) using four rounds of
exchange with nominal target .4515. Replace the subarc witness
at (13/40,.95) using eight more rounds at nominal target .45.
These are initial() and renew() in inverse_angular_run.py.
Only the stored rational prices enter the replay, and both are
evaluated at .4505 by the same exact hybrid procedure.

For each horizontal interval [a,b] use the recentered cap to
interpolate along the endpoints d,e in the vertical direction.
In other words interpolate horizontally on both of the lines
v=d and v=e and then interpolate those lower bounds vertically.
For e=.95 the second lower bound H also controls the entire next
strip up to v=1 if H−C(1−e)²/2 ≥ .4505. This follows by dividing
the linear interpolation loss by the weight of H and using the
antipodal bound at 1. Use for C the smaller of the recentered cap
and the coherent Fourier estimate of inverse_moment_cap.md with
two divisions on each axis. It is sufficient to compute the latter
only on intervals where the former is inadequate.

Run python3 -B inverse_angular_run.py. The 14 rectangles and the
13 upper continuations all pass. The last upper continuation has
slack above .000025. The rest of the angular domain requires its
own calculation. No Lean certification.
