# An eighth strip pair beyond all correction supports

OpenAI Codex. Informal geometry with exact Python comparisons.
Use the optimized deformation of transport_search.py. Add a
horizontal lift starting at word 0212021201210121012101, its
opposite-sign mirror and their two rotations. The new amplitude is
10⁻⁶ in magnitude. The signed isolated strip variation exceeds
4.35415×10⁻¹⁷ in the original normalization. Its nonzero value
also distinguishes its mirror within the same direction.

## Incidence and the old correction

In the flat frame the real centroid coordinate on a horizontal chain
alternates between the starting coordinate and the coordinate of its
next face. This follows since either sloped crossing changes the real
coordinate by −1/2 on one parity and +1/2 on the other. Each old
horizontal chain therefore has absolute centroid projection at most
3.5. The added lift and its mirror have centroid projection at least
16 in their own direction. The three oriented normal projections
sum to zero. Consequently a face meeting any new strip belongs to
at most two strips in total. Two old projections cannot compensate
one new projection, one old projection cannot compensate two new
ones, and three new projections are all positive. The matrix check
can therefore over-approximate by considering every two-direction
signed pattern involving an added label.

All witness tiles in the edge and local-mask score tables have
centroids of modulus less than 10, as checked from their coordinate
keys. Each support of the original correction witness is inside
one or two of those tiles. The transport estimate still holds in
the subspace of Sobolev tests supported on their union, since the
old correction is witnessed there and the dual residual bound applies
to any test in that subspace. This also holds after subtracting the
divergence-free tests because they pair to zero against every gradient.
The added strips avoid these witness tiles, so the transported lower
correction stays valid with the additional amplitudes.

## Increment in the direct gain

There is a universal tile upper bound for radial energy on the
new chain. In the local source chart the tile lies in |u|<.607.
Its pullback logarithmic derivative has modulus at most

    (1−|z|²)/((|z|−.607)(1−.607)).

Here z is the source origin in the tile chart. When |z|>.995,
integration over the enclosing disk with normalization dA/(2π)
gives radial mass below 8(1−|z|²)². The script verifies this
condition on the finite chain and uses the contracting ends for
the rest. The endpoint squared deficit falls by at least a factor
of four per step. Thus the normalized mass upper is the sum of
these tile bounds and a geometric remainder.

For the overlap with old strips it is enough to retain only new
tiles with one of the other two centroid projections in [−3.5,3.5].
Each end moves in its own vertical direction by √3/2 per step
while the horizontal displacement alternates. Therefore both
other projections are monotone on each end. At the end of the
finite check both have passed the old band.

The isolated gain is at least a times the certified variation
minus its trace excess times radial mass. Indeed the isolated
conductivity has both diagonal entries at least one and horizontal
off-diagonal magnitude a/(1−Ra²)≥a. For two active directions
subtract the two isolated tensor increments from the full increment.
The row sums bound the norm of this residual. Charge old-new
terms on the overlap mass and new-new terms on the entire new strip
mass, which may count twice. The normalized gain increment exceeds
**2×10⁻²²**. This slightly improves the unrounded bound and
demonstrates that the seven-pair family still admits additional
compatible lifts. The current short decimal cap is unchanged.

Run python3 -B far_strip.py for the gain and shape check, or
python3 -B transport_search.py --far for the combined bound.

The combined exact replay rounded the cap upward to
**.4718562315510407637379657502**.
