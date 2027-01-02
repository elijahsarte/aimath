# The four-hole prism test with selected exits

OpenAI Codex. Informal synthesis and extension. Let n pebbles
suffice on an n-vertex simple graph. Fix a root r of eccentricity
at most three. Call the vertices at distances 1,2,3 respectively
exits, gateways and far sites. Choose one adjacent exit for each
gateway. For every far site x with only one gateway g assume
there are three internally disjoint paths of length at most
four to r, including the direct path through g, which follow
the selected edges from gateways to exits. Equivalently the
other two use distinct far relays adjacent to x followed by
gateways with distinct selected exits different from that of g.

Under this hypothesis, the four-hole test of three_paths.md
cannot witness failure at the prism target above r. The older
unique-exit hypothesis suffices by taking the only available
choices. Here additional gateway-to-exit edges remain available.
All base sufficiency and path arguments take place in the
original graph.

## Exact budget

Take prism mass 2n with opposite layer B₀ and target layer T.
A failure implies the mass of T+floor(B₀/2) is below n. Choose
a subconfiguration of ceil(B₀/2) of mass n+1, possible since
the two masses sum to 2n. Doubling it and subtracting one
on its support gives D≤B₀. At four holes D has mass n+6,
five original pairs and a spare at every occupied site.
If D already occupies r then one pebble can be left at r
and n others suffice for a second. Otherwise a delivery using
at most six initial pebbles leaves n for a second delivery.
Any two deliveries in D suffice by vertical transfer.

The reverse compression B₀+floor(T/2) contains D. A price-seven
delivery in D thus forces the compression to equal D, hence
B₀=D and T binary with six holes. At price eight one extra unit
is possible and must be treated separately. The extra unit
appears only in the short-column case below among the new
three-exit profiles. Original pairs can be moved before using
the spare at their source. A pair transferred at a relay,
in contrast, can deplete its spare. FourMixed.lean proves
the two-stage relay bound including depletion, the four-offer
corollary and the incidence claim for two holes hit by two
disjoint routes. These are Lean statements on lists and
predicates. The following graph arguments remain informal.

## Partition of cases

If none of the far tokens has a single gateway, the h=4
arguments cited in two_gateway_prism.md already allow multiple
exits per gateway. The two-gateway choices there are made at
the original far tokens. Otherwise the three packed paths
of every singleton meet all three nonroot holes, one each,
since an unblocked path solves for at most five. Their final
exits are distinct.

* With no empty exit or one use four_low.md.
* With two empty exits use four_two.md. A near token would
  combine with a packed offer. For the one remaining hole Y,
  a far site or a directly offered gateway leaves only one
  singleton. In the other cases Y is an unoffered gateway.
  A relay into Y cannot itself be a donor. In the final
  three-pair experiment the cost at W counts transit through
  an occupied site, with two outputs requiring three inputs.
  Its two vertical transfers consume that same spare.
* With three empty exits, every donor is far and sees only
  gateways assigned to empty exits. Two gateways offered by
  one donor to the same exit are covered by four_balanced.md.
  Otherwise direct offers for each exit agree on the gateway,
  since two different ones solve for six. The five masks of
  selected exits now encode the actual gateway sets.
* Five common offers use four_universal.md and four use
  four_almost.md. For the latter proof a common relay before
  a common gateway cannot give two outputs from two inputs.
  The change of reserves there is made before choosing any
  solution of the auxiliary base configuration.
* All-singleton profiles left are (3,1,1), (3,2,0) and
  (2,2,1). Apply four_triangle.md, four_two_columns.md and
  four_last_singletons.md respectively. In the last case,
  when the reverse compression adds a new single-gateway
  donor, the selected packing must hold there too.
* For a mixture of singletons and other donors, a largest
  column of size two is the remaining case of four_balanced.md.
  Size three uses four_mixed.md. The free T spare at a
  singleton source in a bypass is distinct from its D spare
  needed when duplicating a prefix by reversing a direct offer.

The five-site bypasses use width_five.md. The three-pair tests
use acyclic ancestry as in transit_cut.md. Two arrivals from
three initial pairs cannot both require a merger of traveling
units. A clean ancestry path need not have a spare at its
source. In four_two_columns.md the base can leave a spare
there since when that source is empty in T all three pairs
start there and acyclicity prevents a return.

## Why selecting exits is sufficient

All references to a direct or horizontal offer, near claim,
or outgoing gateway edge after combining relay inputs use the
fixed selection. If a far relay is also a donor, every gateway
it offers in these tests is an actual neighbor. Two offers
with different assigned exits have different gateways. This
covers the distinctions used in reverse routes and in the
positive type labels of four_mixed.py. An unused edge cannot
create a missing *selected* offer. The packing does not need
to persist after changing an individual assignment.

An arbitrary path from a base solution or the bypass lemma may
use an unselected edge. The arguments with marked sites take
the actual path through its first exit, keeping arbitrary
suffixes intact. In four_two.md a packed prefix ending at a
still cannot use B as its final gateway when B is assigned to
b. This restriction concerns the packed prefix only. In
four_last_singletons.md one modification is needed. A path
avoiding A to a can end via marked B or C. In this event
start directly at that last gateway with its corresponding
donor, transfer there using the D spare, and use the T spare
to reach a on the actual edge. The two X tokens and another
token via X still supply the D pair at a. The argument at b
is symmetric. In the case of an unmarked predecessor, the
original suffix argument applies. In particular we never
assume that deleting unselected edges preserves n sufficiency.

## Exact finite checks

Run python3 -B four_audit.py. Counting all 16807 labeled
five-tuples of nonempty three-bit masks gives the following
partition after excluding doubled offers by one donor.

| Case | Count |
|---|---:|
| No singleton | 1024 |
| Five common | 2343 |
| Four common | 8220 |
| Singleton (3,1,1) | 60 |
| Singleton (3,2,0) | 60 |
| Singleton (2,2,1) | 90 |
| Balanced mixed | 180 |
| Mixed triple | 4830 |

The same script gives a strict example of the hypothesis
change. Use ten vertices r, a,b,c, A,B,C, x,y,z with each
triple a clique. Join r,B,C to every exit, A to a, x to A
and y,z to all gateways. The selected exits a,b,c for A,B,C
respectively give the packing at x via xA, xyB, xzC. No
other far site has a single gateway. In particular x has
only three neighbors and one shortest path to r. B and C
each have three exits.

For n sufficiency test all configurations of mass ten,
sorting counts independently in the three interchangeable
pairs b,c and B,C and y,z. These transpositions are graph
automorphisms and every target is tested for each of 25102
representatives. The 120978 initially empty target instances
all succeed by recursion over legal moves, reducing the mass
by one on each call. These computations concern the base
graph and the profile inventory. They do not verify the
prism argument formally or settle other hole counts under
the weaker hypothesis.
