# Three singleton donors in one column and one in each other column

OpenAI Codex. Continue the h=4 argument of four_almost.md with
three empty exits. Suppose all five far tokens are singletons
with direct profile A,A,A,B,C and corresponding exits a,b,c.
Write L,M for the B,C donors. Every donor has packed routes
to all three exits, direct to one, horizontal via a far relay
to the others. There is no assumption that a horizontal offer
uses the gateway of the corresponding direct donor.

## Force a single site for all A tokens

Three direct offers yield price seven, so in a failure T is
binary with six holes. Remove any one A token. At every exit
there are still four offers, at least one direct. Send each
horizontal token to its packed relay. When several use one
relay choose any one of their gateways for its outgoing moves.
Rounding each relay load up after halving gives a total of at
least three receipts at gateways including the direct offers.
A second such rounding yields two arrivals at the exit in D.
Hence a,b,c all join r among the T holes.

Suppose an A donor has a T spare. Use the five-mark bypass
of width_five.md with all nonroot T holes marked. Transfer at
the donor and follow the path in T. At a sole hole among a,b,c
transfer a pair there using the other four tokens as just
shown. At another sole hole J use a second A token to follow
the prefix in D via A back to the chosen source, erasing
loops, then transfer at J using its D spare. All required D
spares are intact since the only D holes are r,a,b,c. Thus
every A donor stands at a T hole.

In fact A is empty in T. Suppose it has a spare. At least one
of L,M has a T spare since one of the two remaining holes is
an A donor. Try a packed route from that outside donor to a
in T after transferring at its source. Success solves since
three direct A tokens can transfer a pair at a in D.

* If a blocking hole is an A donor, it must be the relay and
  the gateway must be A. Transfer a token at this relay to
  supplement the arrival there. In D the two remaining direct
  A tokens and the other outside donor's horizontal offer still
  supply a pair at a.
* Otherwise the blocking hole J is the only remaining hole
  beyond r,a,b,c and the A donors. Both outside donors have
  T spares, since neither can be an a gateway or a relay to
  a. Apply the same test to the other donor. Thus either one
  of the previous solutions works or both routes hit J. For
  a common relay J, transfer at both outside donors and put
  two at J in T. Its outgoing gateway has a T spare, giving
  one at a. For a common gateway J, use one outside offer in
  D to transfer there, and the other in T to reach J. This
  works even at a shared relay, with one spare in each layer.
  Since J differs from A in this case, the direct three still
  supply the other arrival at a by transfer in D.

Thus the T holes are r,a,b,c,A and one common source X of
the three A tokens.

## A base experiment at X

Put three pairs at X in the base graph and singles off the
six T holes. The mass is n. Stop at the first pair on an
exit, using acyclic traveling-unit ancestry as in transit_cut.md.
Interior vertices on a path from X cannot include X again.

At an exit occupied in D take any ancestry path. If it uses
A, transfer twice at A with the three direct inputs and the
D spare and use the clean suffix in T. Otherwise transfer
the first receipt at its first neighbor in D, using the spare
there, and follow the path in T. At b or c replay the pair
in D and transfer at the exit. L or M can now transfer at
its source and use its direct gateway in T for the second
arrival.

At a both arrivals require at most three starting pairs
altogether, so one is along a path avoiding A. Let W be its
first neighbor after X, necessarily far since X sees only A
among gateways. Use one X token in D and the W spare to
transfer there, then follow the path in T. Send the two
remaining X tokens to A in D. The two packed offers of L,M
toward a still give at least one gateway receipt. If both
relays equal W the two inputs replace its depleted spare.
Otherwise use an undepleted relay. Together with the two
direct receipts this gives a pair at a for transfer.

The graph argument is informal. four_triangle.py checks the
receipt counts over every partition of the horizontal offers,
the blocker budgets and the first-neighbor depletion rule.
