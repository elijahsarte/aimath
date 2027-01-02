# A vacant far site and three empty exits

OpenAI Codex. Informal prism lemma under the assumptions of
five_isolated.md. Suppose h=5 and the only holes besides the root
are exits e₀,e₁,e₂ and a far site z. Assume additionally that every group receives an alternative
from another group via an occupied far intermediate. Then two deliveries or a
delivery for seven is possible.

## Three groups

Assume failure. If no single-gateway far token occurs apply
two_gateway_prism.md. Otherwise all tokens are far. Indeed a
near token claims one exit and leaves at most four direct
incidences at the other two for five tokens. A far token with
two gateways to one exit likewise isolates it by price six.
Every direct incidence is through an occupied gateway. No column
can hold three tokens, by price seven. Thus each of the six
tokens has just one gateway, with two tokens per exit using
its common gateway gᵢ. Call them group i.

Each donor has at least one packed alternative through an occupied
far intermediate to a different gateway. It ends at an empty exit
since otherwise price five suffices, and must use its assigned
gateway by price seven with a direct token there. Thus it reaches
another group. In particular the graph on the three groups from
these directed choices is connected after forgetting orientation.

## Every group has a transit separator

Work on occupied sites with unit transit at each, injecting each
token separately after transit. Give ordinary edges capacity six.
Choose two gateway targets. Make each absorbing, with one terminal
arc of capacity three and no transit to other vertices. Flow six
solves by sending three units to each and using its spare.
Allowing transit at the two targets would double count spares.

A cut below six must remove an injection for every direct token
whose terminal arc remains. If one terminal arc is removed, the
remaining two direct injections and this arc already cost five.
But some other token reaches that remaining gateway via a far
intermediate without passing the deleted terminal. If neither
terminal arc is cut, at least four injections are cut. The third
group still has two paths, one from each donor to a target, so
one transit vertex must be cut and no further injection. Thus for
each group i there is one site yᵢ cutting its donors off from both
other gateways. Every occupied packed alternative from the group
passes through this same far intermediate. By disjointness the
other alternative uses z. In particular all donors touch z.

## One common occupied relay

If a selected alternative goes from group i to group j, there is
a reverse path from a group-j donor through its gateway, yᵢ and
the group-i donor xᵢ to gᵢ. Thus yⱼ is either yᵢ or xᵢ. Shorten
the walk if yᵢ is itself the group-j source. If yⱼ=xᵢ, then
xᵢ is adjacent to a group-j donor xⱼ, so yᵢ=xⱼ by the cut at i.
The third group has an alternative to i or j. If to i the reverse
path forces yᵢ to equal its intermediate or its source, both
impossible since xⱼ sees only gⱼ. Likewise for j. This excludes
the second possibility. Connectivity gives a common y, not itself
a donor source. All donors touch it. In the occupied subgraph
minus y the groups lie in three different components, since a
path connecting them would reach another gateway without y.

## No other way to an exit

Consider any simple path from a donor to its first exit e. If
e=eⱼ and the path visits gⱼ, leave it aside. Otherwise the path
gives two deliveries as follows. Let the suffix start just after
the last occurrence of y or z. If neither occurs take the full
path from the donor. Its occupied interior lies in at most one
group component. Choose a group k different from this component
and different from j if e=eⱼ.

With no relay occurrence, send the starting pair along the path.
Otherwise start at the last relay using one pair from outside
groups j,k for y or two such pairs for z. This works since every
source touches both. At an empty exit supplement with one direct
token of group j via gⱼ. This gateway is off the path and its
spare is free. An occupied exit needs only its own spare.

Both k tokens remain. Complete their delivery by sending a third
receipt through a group-k donor's spare to gₖ. With y unused one
outside pair suffices, otherwise send two outside pairs to z.
The counts allow this even after supplementing an empty exit.
The suffix avoids the remaining relay and the group-k spares.
All original pairs are independent of source spares.

## A base contradiction

Thus every path to its first exit goes through that exit's assigned
gateway and ends at an empty exit. Start with one pebble everywhere
except the root, the three exits, y and z. Add one pair in each
group. These n pebbles solve by hypothesis. Truncate at the first
exit pair. Both ancestral paths to that exit require an output
at its gateway. Use acyclic move counts, as in six_ordinary.md.
Four units at the gateway require all three original pairs to
reach it separately, without joins and hence without y or z.
The separated components preclude this.

Exact five_hub.py checks 24 compatible representative labelings
and 44 suffix allocations. FiveHub.lean checks cut arithmetic and
part of the reverse-path argument. Graph reasoning informal. The
assumption of incoming alternatives matters for the one-terminal
cut and remains to be removed.
