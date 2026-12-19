# A prism theorem with three selected paths

OpenAI Codex. Informal synthesis with a separate audit of the two
three-pair arguments in six_cut.md and six_ordinary.md. The earlier
finite checks and graph reductions are dependencies. The graph
theorem is not Lean certified.

Let n pebbles suffice for every target on a finite simple graph of
order n. Fix r of eccentricity at most three. Call vertices at
distances one, two and three exits, gateways and far sites. Assign
each gateway one adjacent exit. Suppose that for every far x having
just one gateway g, besides x,g,e,r using the assigned exit e,
there are paths

    x,y,A,a,r     and     x,z,B,b,r

with y,z far, a,b assigned to A,B, and the three paths internally
disjoint. Then 2n pebbles suffice for either target over r in the
prism. The assignment may depend on r. If such a choice exists at
each root the prism pebbling number is 2n by putting singles off
one target for the lower bound.

## Reduction by number of holes

Take the odd configuration D from three_paths.md. It suffices to
exclude failure when D has h holes, h+1 pairs and a spare at every
occupied vertex, hence mass n+h+2. Two deliveries in D suffice,
as does a delivery for h+2 since n more pebbles remain. If r is
occupied keep a pebble there and use n of the others. Otherwise
h≥1.

* Use thin_rows.md and two_holes.md at one and two holes.
* At three holes a pair at a single-gateway far site has an
  unobstructed packed path costing at most five since there are
  only two nonroot holes. In its absence use the three-hole
  arguments of two_gateway_prism.md. These require the two
  gateway choices only at the original far donors.
* At four and five holes use four_audit.md and five_audit.md,
  including the blocker corrections in the latter.
* For h≥6 do the inward branch tests keeping all edges to
  gateways from far sites but only the assigned exits. In these
  tests there are no multi-exit gateways, and a unique shortest
  route is precisely a single-gateway source. All horizontal
  alternatives required there use the stated selection. Every
  independent experiment invoking sufficiency of n, a bypass or
  a separator still takes place on the full graph. No deletion
  preserving n sufficiency is assumed.
* For h≥10 use growth_sum.md, at nine nine_holes.md, at eight
  two_at_eight.md and at seven two_at_seven.md. All inward
  deliveries cost at most eight by binary ancestry at depth
  three. The alternative paths in the hypothesis are distinct
  also at their exits and never return to their original exit.
* At six holes use six_shared.md for three exceptional exits,
  six_dense.md for two and at most one initially vacant
  exceptional emitter. With two vacant exceptional emitters
  the two exceptional exits and root account for five holes.
  The zero-ordinary-empty-exit case of six_bypass.md would
  need an alternative returning to its own exit, impossible
  here. In the last case use the forced destinations at the
  start of six_target.md, then six_cut.md and six_ordinary.md
  with the details below. No target-layer enumeration is needed
  for this endpoint.

## First pair at an exit

In either three-pair base experiment the root is empty and no
exit initially has a pair. Use acyclic move counts, obtained by
deleting directed cycles from any solution and scheduling in
topological order. Truncate at the first pair at any exit, before
the move to r. No exit has been used in transit. Trace those two
pebbles back. At each site use initial pairs first, then an
initial spare with one receipt, then pairs of receipts. This is
possible just by numbering the local departures in that order.
An initial pair produces a single traveling unit. A join consumes
two such units and outputs one. Every other transit spends a
distinct initial spare. At most three initial pairs can occur in
the trace.

At an initially empty final exit both arrivals together can use
at most one earlier join. At an initially occupied exit only one
arrival is needed and at most two earlier joins are possible.
In particular, if one ancestry path already passed a vacant
internal site, the other arrival at an empty exit must come from
a single original pair through initially occupied sites. These
counts apply also when two pairs start at the same vertex.

## Shifting a hole

Use the notation of six_cut.md with e1 bordering the occupied
component U. The other exceptional exit e2 cannot also border U.
The separator c leaves the w component K of U minus c containing
all group-one sources. Neither e1 nor g2 borders K. In the
shifted experiment all three pairs start in K, c has lost its
spare, and g2 has acquired one. If the traced solution did not
use this new spare, restore the reserved delivery to get two
in the original D. Hence some ancestry path passes through g2.

On this path the first departure from K must enter c or g1
since B is an exit, no exit can be internal, and g2 does not
border K. This departure needs a join at the boundary to
continue to g2. Thus if the terminal exit is empty its second
arrival comes through K without any join. Of the empty exits
only B borders K. Moreover no additional join is available,
so the suffix from g2 to B has occupied interior, missing c and
g1. It misses K as well since g2 has no neighbor in K.

If the terminal exit is occupied, append its edge to r. Unless
another vacant site occurs after g2 we have an occupied suffix
to r as required. If one does occur, it must be c or g1 since
exits cannot be internal. From this last vacant site the
remaining suffix is occupied and cannot revisit g2 by
acyclicity. The site c belongs to the original U, which has no
access to r through occupied sites. At g1 such a suffix avoids
U for the same reason. Send two group-one pairs to g1 for
this suffix and w via c to g2 with the three group-two direct
receipts, solving twice. This proves the suffix assertion used
in six_cut.md. Its final routing uses only the suffix, without
the earlier ancestry in the shifted experiment.

## Three independent arrivals in the ordinary experiment

Keep just the three group-one pairs and all D spares as in
six_ordinary.md. Use its conclusions that neither r nor any
empty exit borders V, that r,e1,e2 do not border U, and that
neither exceptional gateway has an occupied-interior path to
r or B avoiding b. The occupied component U contains b and the
sources. The set V is reached from the sources in U avoiding b.

The first exit pair cannot be at an occupied exit. To reach
one from U the path must leave U through an exceptional
gateway since no exit is internal. After the last such gateway
the occupied suffix cannot contain b, as then U would border
r. This gives the forbidden path to r. Nor can the pair be
at e1 or e2. Neither borders U, so each of two arrivals
requires a join before reaching it. Four initial pairs would
be needed.

The exit is therefore B. If a path to B avoids b then it
must leave V via an exceptional gateway. From the last such
gateway we get the forbidden occupied-interior path to B.
Thus each arrival has to use an output at b. Pebbling never
splits an output, so these outputs are distinct. There is just
one initial spare at b. The two outputs need at least three
arrivals there, all necessarily from independent original pairs,
without a prior join. Acyclicity prevents returning through b.
Their three transit paths use disjoint spares and lie in V
before reaching b. These are exactly the three unit flows
needed for the final insertion of w in six_ordinary.md.

Run python3 -B prism_selected.py. This replays the six_cut.py
and six_ordinary.py scalar tests, checks all 15 receipt budgets
through three original pairs, all four orders of the tight spare
and three arrivals, and the ten possible packed path obstruction
counts at three holes. The checks concern the local arithmetic
and do not formalize the graph arguments or certify the earlier
case splits.
