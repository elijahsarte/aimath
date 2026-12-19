# Three Z-only tokens spread across two or three sites

OpenAI Codex. Informal solution under three_vacant.md when
each of the other three tokens is a singleton. They see A,A,B.
The three Z-only tokens occur at two or more sites. Continue
to exclude price seven. Every singleton has packed alternatives
to the other two exits, and those to a,b use A,B by price seven.

## Vertical tests

Two direct A offers plus one horizontal suffice for price eight.
Hence failure forces the binary T case with seven holes. These
include r,a,b,c. At b use the B donor and three Z-only offers
via b relays. At c use three Z-only tokens and one reverse A
route through A and a packed a relay back to a Z-only site.
At every relay count the original pair separately from its spare.

The direct vertical path of each A donor must be blocked in T
at its site or A. Indeed one direct and three horizontal offers
remain for a in D. The B donor's direct vertical path must also
be blocked, since all five other donors have horizontal offers
to B yielding at least three receipts by rounding up. The two
types of blockers are distinct and neither can host a Z-only
token. Of the three residual holes at most one therefore hosts
a Z-only token, so some such site has a T spare.

Use the following observation repeatedly. An A donor and the B
donor can each supply Z in D through disjoint reverse routes.
Choose distinct Z-only sites X,Y, with packed relay pairs
R_X,S_X and R_Y,S_Y to A,B. Use R_X and S_Y if distinct.
If equal, that relay also serves B from X, so use it from X
in reverse from B and use R_Y in reverse from A. The relay
sites are different from X,Y since they see live gateways.
Donor coincidences with relays do not consume their spares.

If Z has a T spare, send one Z-only donor vertically over a
spare and through Z to c. The remaining two Z-only donors and
the two reverse routes suffice for c in D. Thus Z is empty
in T, leaving exactly one blocker per live column and all
Z-only sites occupied in T.

## The two A donors

If an A donor has a T spare, follow its packed c route in T.
Its intermediate far relay W sees a gateway to c, hence cannot
be a singleton live donor, and has a T spare. An occupied
gateway to c also has a T spare. In that case reach c directly.
If the gateway is Z, supplement the T receipt at Z by sending
one Z-only token vertically at a site different from W.
This is possible by spread. In either case at least two Z-only
tokens, one A token and the B token remain for the two D
arrivals at c by the reverse observation.

Otherwise the two A donors share a site L at the unique a
blocker, so A has a T spare. Take any Z-only token at X.
Its packed a relay R must be a T hole since otherwise a vertical
move at X reaches a, with two direct and two horizontal offers
left in D. This relay sees A, so it cannot be the b blocker.
Thus R=L. Send X vertically and on to L. Transfer one original
A pair at L as well. The two T units at L reach a via A.
In D the two remaining Z-only offers and the B donor's packed
a offer give at least two receipts at A even if all three
use L. The remaining direct donor makes three. This proves
the claim. The concentrated and nonsingleton cases are separate.
