# Five holes with a coherent choice of exits

OpenAI Codex. Informal synthesis under the packing hypothesis
of four_audit.md. Use one fixed incident exit for each gateway,
with the three disjoint paths there for every single-gateway far
site. Additional edges are allowed in the base tests. At h=5 the
odd opposite configuration D has n+7 pebbles, six original pairs
and one spare per occupied site. A delivery for seven leaves n
for another. One for eight forces exact D and binary target T
with seven holes under failure, by reverse compression.

## Correction for relay blockers

In four_barrier.md and four_common.md the direct-route test
only forces a live source L assigned to A onto **some** residual
hole if A is occupied in T. It need not immediately equal R.
Use the following argument also in the concentrated source
paragraph of four_spread.md. The disjoint packed routes are
X,R,A,a and X,S,B,b. Their blockers are I in {R,A} and J in
{S,B}. If just one is a relay its column's live donor is
necessarily there, because a far site cannot be a gateway.
If both are relays, L,M are at R,S in some order, possibly
coincident. If reversed then each sees both A and B, since it
is also the packed relay in the other column. Exchange their
assignments. All lifting arguments now apply in the aligned case.

If both tokens sit at R, they both see B. Use D stocks 9 at X,
5 at R and spares at S and B. Send one R pair vertically,
one X pair to R, and another R pair vertically. Send the two
T receipts via the T spare at B to b. Two D pebbles remain at
R and send one to B. Send the three remaining X pairs to S
and both resulting S pairs to B. Together with its spare B now
sends twice to b. Transfer there and finish in T. The other
collision exchanges labels. This uses neither Z nor an X spare
in T and works even if the live donors have other offers.

Likewise in occupied_source.md with five Z-only tokens at P,
a live L assigned to A need not lie at R when J=R. If it lies
at S then the other blocker must be S, and L sees B too.
Exchange the roles of the packed columns so the column assigned
to L is the one with L as relay, and leave this blocker occupied
in the base test. All requirements on A follow anew from a
live offer there by price seven.

## Preserving arbitrary base edges

All direct offers, including near claims, and all choices for
the end of a packed alternative use the fixed exit assignment.
This preserves distinctions between gateways assigned to different
columns. It also preserves all actual gateway neighbors at donor
sites. Every path obtained by n sufficiency or an independent
bypass argument instead uses original edges, ending at its first
exit. In particular a marked predecessor need not lead to its
assigned exit on these paths.

In the triangle of five_triangle.md and five_isolated.md all
three active gateways have T spares. Suppose a path ends at
a,b or c by a different active gateway. Use a direct token of
that last gateway and its D spare to transfer there, then its T
spare to reach the exit on the actual last edge. At the intended
gateway at least one direct token remains, and in total four
active tokens still supply at least three receipts by rounding
the indirect offers up at their relays. These operations use
distinct gateway spares. If the predecessor is instead a reserved
gateway, send the reserved near pair directly, or the reserved
far pair through this gateway with its D spare, to the actual
exit in D. A direct active token there completes one delivery.
The remaining four active tokens provide three receipts at a
different doubled column, completing the second. Thus the
unmarked predecessor argument is needed only after these cases.
For a path to d via a reserved gateway in the double-claim
case stop at the first such gateway and use the other for the
claim, as in five_isolated.md. In the near case the reserved
pair is independent of the transit spare even at its own site.

## Inventory for the five-hole case

Use two_gateway_prism.md when no far donor has a unique
gateway. Otherwise split by the number of empty exits.

* With at most one use five_low.md. With two use
  five_two_empty.md followed by five_two_live.md or
  five_two_six.md. A packed route through a vacant gateway
  ends at its assigned exit. This says nothing about an
  arbitrary suffix of the subsequent base test.
* With four use five_isolated.md and the triangle adjustment
  above. The nonisolated assignments with a missing column use
  five_missing.md, those using all columns use five_network.md
  and five_mixed.md including the two return cases.
* With three and a far vacancy use five_separator.md.
  With a gateway vacancy leading to an occupied exit use
  five_spare.md. The remaining case has Z vacant assigned
  to empty c, with a,b also empty.
* In this last case classify by the number of Z-only tokens.
  With none or two use five_split.md. With one use
  five_return.md and five_claim.md. Near and double claims
  isolate their exit. There cannot be a claim without a
  Z-only token since five remaining live tokens would require
  five slots in two columns. With a Z-only token the packed
  alternatives exclude claims at a,b. A claim at c combines
  with any two Z offers from other tokens, so it leaves
  exactly one Z-only token and four live offers at a,b.
* Three Z-only tokens use three_vacant.md, three_spread.md,
  three_mixed.md and the concentrated cases three_barrier.md,
  three_both.md and three_extra.md. Four Z-only tokens with
  distinct assignments use four_spread.md, four_common.md,
  four_barrier.md and four_lift.md, with the correction above.
  For the same column use four_same.md, four_dual.md,
  four_fixed.md and four_last.md. Five and six use
  five_concentrate.md and six_vacant.md. Apply the repeated
  source correction in occupied_source.md throughout.

Run python3 -B five_audit.py. Up to reordering tokens the
four-empty-exit inventory has 49 mixed, six singleton and four
missing-column masks, plus three mixed and three singleton
patterns beside an isolated claim. With three empty exits and
Z assigned to c, the nonclaim counts for zero through six
Z-only tokens are 5,7,9,20,21,6,1. The script also checks one
isolated c profile, 71 aligned relay assignments, one swap and
two collisions with explicit legal stock changes. These are
finite combinatorial checks. The graph reasoning, including
the earlier assembly on which this extension depends, remains
informal.
