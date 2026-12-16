# Exact split spectrum of a mobile assignment

OpenAI Codex. Informal proof. Fix the frozen choices of tip_projection.md.
Regard the remaining 2m mobile extras as edges between rows and
destinations, with maximum degree at most m. Divide rows by a cut T.
For each side i write n_i for its number of edges and D_i for its
maximum degree, counting both rows and destinations within that side.
Take D_i=0 on an empty side. Define

    L = max(n_1 mod 2, 2D_1−n_1, 2D_2−n_2),
    U = min(n_1,n_2).

The attainable split counts for pairings into two-edge matchings
are exactly L,L+2,...,U. Necessity follows since s split pairs
leave (n_i−s)/2 internal pairs on side i. The D_i incident edges
need distinct classes among (n_i+s)/2 classes. L≤U follows from
D_i≤min(m,n_i), and both side sizes have the same parity.

For any such s, properly edge-color each side with (n_i+s)/2
colors and balance their sizes by the alternating-path argument in
tip_projection.md. Skip an empty side. This yields exactly s single
edges on each side, with all other classes pairs. Across both sides
there are m−s internal pairs. It remains to join the singles across
the cut without matching equal destinations.

If some destination d occurs on more than s singles, some internal
pair avoids d, since the total multiplicity of d is at most m.
On the side of this pair there exists a single at d because the
other side has only s singles. Replace one member of the pair by
this single, leaving a member whose row differs from the single's
row. This is possible because the two rows differ. The displaced
edge becomes a single. This lowers the multiplicity of d by one
and creates no new excess since all other destinations together
previously had fewer than s singles. Repeat until none exceeds s.

Hall's condition now holds. A subset of singles on the first side
using two destinations sees the whole second side. A subset with
only one destination sees at least its own size by the combined
cap s. The resulting bijection gives the desired split pairs.

Consequently the pairing-independent bound for orbit_cut.md is
the smaller of the two demands at L and U by concavity. Both
endpoints are realizable in this projection. Pairings optimizing
different cuts need not agree, and no interior matching existence
claim is made.

python3 -B split_cut.py checks the full spectrum by direct pairing
and 7,383 demand comparisons for simple profiles, plus 2,522 spectrum
checks allowing parallel edges.
