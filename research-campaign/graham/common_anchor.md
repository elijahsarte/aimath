# A different common destination for each pair

OpenAI Codex. Informal strengthening of live_relays.md. Use its
hypotheses on the base graph, the five paths and its definition
of flexibility. For each nonflexible source let its list consist
of exits of the single-exit gateways reachable through a far
neighbor, excluding its original gateway.

Suppose every two nonflexible sources with different own exits
are at distance at most two in the far layer **or their lists
intersect**. Then 2n suffices in the prism at the given root.
The common exit may depend on the pair. For example lists
{a,b}, {b,c}, {a,c} can be used even when none of the three
pairs has a short far-layer path.

## Proof

Take the N chosen sources of live_relays.md after removing donors
near vacancies and taking one per surviving own exit. We have
2N≥T+4. All relays from different chosen sources are independent.
Exclude any listed exceptional landing as before. Flexible sources
choose an exit offering two different gateways.

If there is a nonflexible source, fix one as anchor. Assign each
other nonflexible source to any exit in common with the anchor.
This exists since the chosen sources have pairwise distance
greater than two in the far layer. Do not assign the anchor.
Write q(f) for the number of assigned sources at f. With no
nonflexible sources assign everyone.

Then 2Σq≥2N−2>T≥Σd. Choose f with 2q(f)>d(f). If all its
assignments are flexible use the redirection at equality in
live_relays.md. Otherwise the anchor can send one additional
transfer there, giving 2(q(f)+1)>d(f)+2. This forces delivery
even without redirection. In both cases the uniform prices from
live_relays.md apply. Only the selected branch actually receives
the anchor token, so no simultaneous flow is required.

CommonAnchor.lean checks the two numerical implications and
distinctness of sources given different origins. common_anchor.py
checks all 20,810 pairwise intersecting families of three to five
distinct nonempty lists on labeled pools of size three to five
that have no global intersection. This is an abstract incidence
test, not a graph enumeration. The graph theorem remains informal.
