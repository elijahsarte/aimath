# Prism theorem with two disjoint shortest paths

OpenAI Codex. Informal proof using prior Lean lemmas and exact
finite allocation checks. Let n suffice on a finite graph G. Suppose
r has eccentricity at most three and every distance-three site has
two internally vertex-disjoint shortest paths to r. Then 2n pebbles
suffice for the corresponding target in the Boolean prism. In
particular, if this holds at every root then both graphs have
pebbling number equal to their order.

## Reduction and notation

Use the forward compression in three_paths.md. A failure of mass
2n gives D≤B in the opposite layer, where D has h holes, one spare
on every other vertex and h+1 disjoint pairs. The target layer is T.
A single delivery of price at most h+2 from D, or any two deliveries
from D, would solve. The full argument also has access to T.
The following previous arguments use only the two-path hypothesis.

* last_gateway.md handles h≤2 and h≥6 and forces a separator of three
  empty exits for the remaining four-hole case. The large-hole step
  uses the adaptive inward upper bound of gateway_capacity.md.
* three_holes.md handles h=3. twin_bypass.md handles h=5 and the
  four-hole case with two vacant exits. Its mixed row test uses
  one_bypass.py. near_exit.md eliminates a claimed exit.

Thus h=4, the holes are r and three exits A,B',C, and all five
pairs are at distance three. Removing the exits disconnects every
pair source from r. For each pair select two shortest paths with
distinct gateways (distance two) and distinct exits. No two rows
can offer different gateways to the same exit since then six pebbles
suffice. Consequently among the selected paths at most three
gateways occur. If only two occur, choose two distinct exits they
can reach and assign them consistently to all five pairs. Otherwise
each selected gateway has a distinct assigned exit. Label the
gateways a,b,c in descending order of multiplicity, assigned to
A,B',C. In the two-gateway case c is absent and C is unused.

The possible triples of multiplicities are 550, 541, 532, 442 and
433. Three pairs using a common gateway and its spare yield a
delivery for seven. Therefore B=D and T has exactly six holes as
in width_five.md. Both A and B' are empty in T, since at least three
pairs can send two to either exit in B and then one vertically.
A gateway used by five pairs is empty in T since six there in B
give three vertically. A gateway with four or more offers is empty
in T if any offering pair starts at a T spare. Indeed transfer
that pair at its source to reach the gateway in T, use its spare
and send one to the T exit. Three other pairs through the same
gateway in B give the second T arrival. If c is present, c or C
is empty in T since even one incoming pair and the B spare at c
can exploit T spares at both c and C.

## The two paths used below

For positive third multiplicity select a pair i at x offering a,
such that after setting it aside, for *each* chosen exit there is
an allocation of the four remaining pairs giving one pebble there
and two at another exit. The four need only complete a delivery
given a free pebble at the chosen exit. This exact test appears in
suffix_layers.py using works from exit_choice.py. Equivalently,
assign one of the four to the chosen exit and three to another
exit, using their respective gateway spares. For example in 532
select an ac row. The remaining rows are ab,ab,ab,ac.

Apply two_token.md at x. The two paths to the same exit have no
other exit or root inside. If one avoids all selected gateways,
use row i along it and the preceding allocation solves. Otherwise
take the two suffixes from their last selected gateways. They start
at distinct gateways and contain no other selected gateway inside.
If the remaining gateway has multiplicity at least three, assign
one pair to each suffix and three via the remaining gateway, as
verified in gate_suffix.py. This gives two deliveries. Hence the
last gateways must be a,b.

For 550 choose two original pairs, possibly with different sources.
The same artificial test puts precisely those two pairs on the
one-per-site background outside the four holes. It gives two paths
to a common exit, one from each source, with disjoint interiors
allowing one source to be internal to the other path. To justify
this variant, inject the two tokens after the unit transit capacities
as in twin_bypass.md. Use the first exit that receives two pebbles
in a solution of the artificial configuration. Before this happens
no other exit can receive one by the pair count in two_token.md.
Delete r and the other exits. No capacity-one cut to the chosen
exit is possible. A cut using just a source injection would mean
one source cannot reach the exit, so at most one token can arrive.
A cut using a transit vertex v is ruled out by the same weight as
in two_token.md, with weight one per pair on all components separated
from the exit by v, one per pebble at v, and two per pair on the exit
side with individual units counted at the exit. Neither source can
equal v in this case, because its injection bypasses that capacity
and v reaches the exit. This proves the variant by integral flow.

If a path avoids both a and b and ends at A or B', send its own pair
along it and split the others one and three. If it ends at C use
both paths, shortening the second at its last gateway if present,
and reserve three pairs via the unused gateway. If both paths use
gateways, their last gateways are a,b as required.

Moreover every original source in 550 has a spare in T. Otherwise
r,A,B',a,b and that source exhaust the six holes. The bypass fact
with these three exits and a,b gives a path from that source to
a first exit avoiding both gateways, necessarily C by the preceding
one-and-three argument. Its last predecessor has a T spare since
the source is far. Relay one pair there in B and transfer vertically
to reach C in T, which also has a spare. This solves. In 550 choose
x to be the start of the path whose last gateway is a, so x cannot
lie inside its own suffix.

## Duplicate one suffix in both layers

Call a suffix clean if its strict interior has no T holes. The
suffixes have disjoint interiors. For positive third multiplicity
the forced holes r,A,B' and at least one of c,C lie outside both
interiors. The vertices a,b,x also lie outside both interiors.
Thus at most two more holes are available for a,b,x and dirty
suffixes. In 550 at least one suffix is clean since r,A,B',a,b
are empty in T. Use x from the start of whichever clean suffix
is chosen, interchanging a and b when needed.

The remaining allocation always has the following form. Choose a
clean suffix starting at u and write v for the other gateway.
Assign three pairs to u and one to v. Either u has a T spare, or
the remaining pair is at x with a T spare and offers u.
This is checked in suffix_layers.py for each multiplicity pattern,
each qualifying i and each possible vacancy pattern. For 550 the
last pair can always be taken at the chosen path start.

The three B arrivals at u and its spare give four. Send one along
the B suffix and transfer one vertically to T at u. The other B
suffix is supplied by the pair via v and its spare. These two B
arrivals at the common exit transfer one vertically to T there.
At u in T use either its spare or one arriving from x by transferring
the reserved pair at x and using the T spare there. The two at u
now relay along the clean T suffix, delivering a second pebble
at the common T exit. This contradicts failure.

The exact finite tests concern assignments and occupancy constraints
only. The complete prism theorem and the graph reductions are informal.
