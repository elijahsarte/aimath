# Standalone exterior comparison at the shifted threshold

OpenAI Codex. Retain the conditional analytic assumptions of
inverse_clip_cells.md. Take the same shifted threshold
T=.45275855. The earlier branch weakened this to .452546653705
when applying the reflected band test of inverse_anchor.py.
The centered vertical bound of inverse_slope_cover.md gives a
stronger band certificate. With its curvature and derivative
constants the reflected band passes .453321044186 on the
trillionth grid by inverse_anchor_cap.py. Thus the complementary
branch can retain the full T. The reflected argument covers the
whole strip because its gain decreases with the threshold.
The original band assertion is still used for every earlier
rectangle replay.

## Combining corner estimates

At the ten endpoints of inverse_clip_east.md, take maxima of
all available ordinary dual prices from the five families in
inverse_clip_blend.best and the focused prices from the eastern,
zenith and original focus rows. All prices use T. Each is uniform
in the common orientation, so choosing a different row at each
endpoint is legitimate. For each of the three rectangles use
the constant-velocity interpolation of inverse_edge_band32.md
with eight transverse subintervals. If both intermediate prices
are available at height 37/40, also test the two half-height
rectangles separately and keep their lesser floor as another
candidate for that whole rectangle.

Two western rectangles retain the six separately checked prices
of inverse_clip_join.md at the earlier, weaker threshold. Those
antipodal multipliers are nonnegative. These two western and
three eastern panels cover all four joined rectangles where the
old exterior calculation used prices from the interior table.
Thus the outer comparison can now be replayed directly from
the stored dual data, without any 991-node table. The other
panel refinements retain their previous formulas with the
antipodal threshold raised to T.

The smallest of 32 floors is greater than .45257412. It occurs
on [2/5,17/40] times [9/10,19/20]. Run python3 -B
inverse_clip_sharp.py. This is an exact Python exterior result
conditional on the earlier analytic inputs. Improving the global
comparison still requires the interior replay. No Lean promotion.
