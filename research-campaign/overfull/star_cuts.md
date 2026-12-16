# Exact simultaneous pairing test around a center

OpenAI Codex. Informal theorem for the one-toggle family in
close_cuts.md, for a fixed frozen assignment. Use the extra edges
of split_cut.md. For each row v let allowed[v] be the split counts
permitted by the orbit bound for toggling v from the center.
Use the center's own bound if applicable. Cut orientations do not
matter since every interior matching covers an even total.

Try each feasible split count s at the center. Mark the s crossing
extras on each side. If row v has d_v extras and x_v marks, the
toggle splits exactly

    s + d_v − 2x_v

pairs since no pair repeats a row. Thus each toggle constraint
restricts only x_v. On side i the unmarked extras must have even
size 2q_i and maximum degree at most q_i at rows and destinations.
Across both sides each destination may receive at most s marks.

These tests are sufficient. Pair unmarked extras independently
on each side by balanced bipartite edge coloring, and match marks
across sides by Hall's argument in split_cut.md. All toggles then
have the prescribed counts simultaneously. This characterizes
the projected pairing constraints, without producing matchings
of the original interior graph.

For fixed s give each row the permitted integer intervals for x_v
by the formula above and the unmarked degree cap. The orbit bound
is a minimum of two affine functions, so it leaves at most two
intervals per row. Branch only on disconnected intervals. For
each branch solve a bounded integral circulation. Send s units into
each side, through row nodes with these bounds, then across the
individual extras as unit arcs to destination nodes specific to
the side. Give each of those nodes an outgoing lower bound of its
degree minus q_i, truncated at zero. Merge sides at each destination
with capacity s and return 2s units from sink to source. Integral
flows and valid mark choices correspond directly.

python3 -B star_cuts.py compares the circulation in toggle_flow.py,
enumeration of marked subsets and direct enumeration of pairings
on 4,000 seeded profiles of up to ten extras, including repeated
edges and arbitrary allowed sets. They agreed, accepting 1,074.
The tests are finite samples. For at most four relevant cuts a
common one-toggle center may fail to exist.
