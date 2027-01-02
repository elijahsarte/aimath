# Five direct donors at a vacant two-exit gateway

OpenAI Codex. Informal lemma for the h=4 prism test. Let the
holes in D be r, a,b (exits), and Z (a gateway adjacent to
both). Assume each of the five tokens is at a far site
adjacent to Z. Then the prism target is solvable. No short
path packing, common exit assignment or uniqueness assumption
is needed.

A direct delivery costs eight, so the reverse compression
B+floor(T/2) cannot exceed D by two or more pebbles, since
n would remain for a second delivery. Consider its excess
over D separately. As usual pebbling twice in this reverse
compression suffices by transferring the two to the target.

## No extra pebble

Now B=D, and T is binary with six holes including r,a,b.
Indeed four D tokens via Z put two on either exit. Pick
one token at x. At least one of x and Z must be a T hole.
Otherwise transfer at x and follow via Z to a in T, matched
by four other tokens via Z in D and transfer at a.

Use the bypass of width_five.md from x marking Z and all
nonroot T holes except x. This uses at most five marks. Stop
at the first exit. If Z is on the path it is the only mark.
Transfer twice at Z after four direct inputs there and use
the occupied T suffix. If a or b occurs, follow the D path
until its predecessor, transfer with its D spare and continue
with the T spare to that exit. Four other tokens via Z supply
the second arrival in T by transfer there. Otherwise follow
the occupied path in D, leaving four direct Z inputs for
the second delivery.

## One extra pebble in reverse compression

Now work entirely in the opposite layer after compression.
Call an exit other than a,b occupied, referring to its D
stock. A path from any source to an occupied first exit
avoiding Z would deliver directly, retaining four via Z.
There also cannot be any path from Z to an occupied first
exit. To see this, fix such a suffix to r. Route the extra
pebble toward the first of a,b or the suffix (including Z
and r) along a simple path. All preceding vertices have D
spares, and connectedness ensures contact.

* If contact is after Z on the suffix follow it to r, or
  keep the arrival if already at r. Four direct inputs at
  Z suffice for the other delivery.
* At Z supplement with one direct input and follow the
  suffix. Again four inputs remain.
* At a or b two inputs at Z match it. Use two others at
  Z to follow the suffix.

Thus every path from a donor to a first exit reaches a or b.
There are two routes to this exit set avoiding Z, each from
a separate token, using disjoint interior transit spares.
Indeed in the transit_cut.md network take unit injection per
token, unit transit at every nonexit except Z which is deleted,
and unlimited absorption at the two exits. The injection at
a source enters after its own transit constraint. A cut below
two could remove one injection or one transit site. Take any
remaining token and a bypass marking Z,a,b and the removed
site if any, omitting the starting site. The sole mark used
before or at the first exit must be that exit. This supplies
a route avoiding the cut. Integral flow therefore supplies
both paths. Their endpoints need not be different.

Route the extra pebble toward its first contact with Z, a,b,
r or either path. At r simply solve again via four inputs to
Z. At an internal point or source on one path, use the extra
pebble to replace that path's token from the contact onward.
The parallel path's transit spares must be kept intact. If
contact is a source at which the other path transits, follow
the path **transiting** there instead, using that spare.
If both paths start there either one works. Thus just one
original token is used for the two arrivals. Four other
tokens give two more arrivals via Z. At contact with Z the
two paths use two tokens, and the remaining three plus the
extra at Z again give two additional arrivals. At contact
with a or b keep the arrival, use both paths and take one
more arrival via Z from the remaining three tokens.

In every case with four arrivals at a,b at least one arrival
can be assigned freely via Z. Choose that one last to make
both counts even. This gives two deliveries.

Run python3 -B prism_double_all.py for the three bypass budgets,
the immediate vertical case, 24 two-path counts and five
suffix cases. The proof using the graph and integral flow
is informal.
