# Upper strips and shifted comparison at .451577

OpenAI Codex. Keep the hypotheses of inverse_quarter.md
and put the antipodal threshold and the target both at .451577.
The 24-arc shifted test succeeds with the offset .017493088
of inverse_edge_offset.md. For large antipodal values the anchor
covers the band, as its gap has negative slope in the threshold.
This note covers the upper rectangles. The interior is separate.

Use the fourteen rectangles of inverse_edge_strip.py and reprice
at .451577. On heights .9 to .95, as well as the leftmost lower
rectangle, use the same horizontal and vertical interpolation.
On [3/8,17/40] above .95 use inverse_edge_midpoint.md. For the
other rectangles extending to height one, take u=.95 for t≤.3
and u=.975 for larger t. In the latter case check the intervening
strip directly. Let H be a lower bound on the horizontal line
at u. The endpoint at one has the antipodal lower bound. It
therefore suffices to show H−K(1−u)²/2≥.451577 where K is a
vertical curvature cap.

On t in [13/40,7/20] the original one-piece cap fails at this
level. Split the t interval into twelve equal pieces and take the
maximum of their individual caps, each using the entire vertical
interval. This permits the choice of moving rotation to depend on
the t interval, without switching rules along a vertical segment.
The original horizontal bound applies to every orientation for
all twelve pieces. All other required continuations use a single
t interval.

Run python3 -B inverse_edge_raise.py. The numerical verification
is exact Python. The analytic reduction remains informal.
