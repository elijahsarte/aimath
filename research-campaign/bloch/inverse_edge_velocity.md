# Vertical comparison at constant angular velocity

OpenAI Codex. Keep split S=.4518063271 and the assumptions of
inverse_edge_strong.md. On the last upper strip use a common
angular adjustment β(1−v). For a fixed t the endpoint bounds
are uniform over orientation, so β can vary with t without
any derivative of β in the vertical interpolation.

Subdivide each interval [j/40,(j+1)/40] for 12≤j≤16 into eight
equal bands. For a band [x,y]
choose β=(x+y)/2−.12. To bound the vertical second derivative
on this band, compute the expression of inverse_slope_cover.md
with velocities −β, −β and 2t/(1+t²v²)−β, using three equal
subintervals of [39/40,1]. Take the largest of the three upper
bounds. The rotation is the same on all three pieces.

The existing quadratic lower bound on v=39/40 is valid pointwise
at x and y. Interpolating its two values with the same second
derivative cap reproduces that quadratic exactly on the band.
Use its minimum as the lower endpoint and S as the upper one.
Thus each vertical comparison uses the full height 1/40.

Reprice the shifted case by the secant argument of
inverse_edge_chord.md. For the other angular rectangles use
the same formulas as in inverse_edge_strong.md with the new
antipodal threshold in each dual. Take the better of the original
vertical interpolation and this one wherever both apply.
The analytic argument remains informal. Run python3 -B
inverse_edge_velocity.py to reproduce the exact arithmetic.

All 32 rectangle minima exceed .451775. The least is above
.45177733224 on [2/5,17/40] × [39/40,1]. The 828 interior cells
are a separate test at this higher split.
