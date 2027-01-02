# Completing the mixed three-Z concentrations

OpenAI Codex. Informal argument in the same model as
three_barrier.md. The Z-only tokens are concentrated at X.
Handle every live profile not covered by three_barrier.md and
three_both.md. In each case use the packed relays R and S
from X to A and B and the seven-hole binary T test of
three_spread.md. The T holes include r,a,b,c. Assume failure.

## An AB donor

After swapping the columns if necessary, the remaining case
with an AB donor consists of L seeing AZ, M seeing AB
(possibly also Z) and N seeing BZ. Here X,L,N are distinct.
A T arrival at c spending any two of the five direct Z
tokens from X,L,N suffices. Three direct Z tokens remain
and M can send via A,R,X to Z, shortening if M=R.
This applies when the T moves start vertically at the donor
sites and so leave all D spares intact.

Thus Z cannot have a T spare since two vertical transfers
at X would suffice. Of X,L,N at least two must now be T
holes to prevent two vertical transfers at distinct spares.
This leaves M and A,B over spares. Transfer M vertically
through A while L directly and three X horizontally supply
the pair at a in D.

## Two AZ donors

Write L and M for these tokens and N for the remaining B
donor, possibly seeing Z too. The same two-token test works
for the five tokens X,X,X,L,M. This time N can send to Z via
B,S,X, shortening if N=S. Thus Z is empty in T and at most
one of the sites X,L,M has a T spare. Also A must be empty
in T whenever either L or M has a T spare, by the direct
vertical test.

If X is empty in T, only one residual hole H remains. It is
A or hosts both AZ tokens. Indeed with A over a spare both
live A donors must be over holes. In either case B and N
have T spares.

If X has a T spare then both L,M are T holes. Suppose A
also has a spare. R must be a T hole since otherwise X can
transfer vertically through R,A while two other X via R
and both direct live A tokens supply three receipts in D.
If R is an AZ site, transfer one X vertically and on to R
and one AZ pair vertically at R. They continue via A to a.
In D two remaining X and N via B,S,X send three inputs to
R, hence two to A. The other AZ token supplies the third
receipt. This is a contradiction since S≠R and the original
pair at R is separate from its spare. Consequently L=M as
sites and the second hole H is A or R, with H distinct from
L. Again B and N have T spares.

## Use the three-pair base experiment

Use base holes r,a,b,c,Z,H and three added pairs at X.
Every occupied first exit is impossible. Indeed a simple
path to it avoiding Z gives a D delivery from X through
D spares and leaves four direct Z tokens. Otherwise after Z
take a suffix. If it hits L or M start at that site with
its original pair in D, again leaving four direct tokens.
If it hits H=A start via L,A and if H=R start via X,R.
If none occurs, send four direct tokens to Z and transfer
twice. Its suffix solves in T since X cannot recur and all
internal sites and the reached exit have T spares.

For an empty first exit b, transfer N vertically and on
through B. Replay the entire base solution in D since the
three X pairs and all needed D spares are intact. This
avoids any need for two horizontal B offers from the AZ
donors.

For a or c take the clean path avoiding Z,H guaranteed by
the one-loss count of six_vacant.md. With X empty in T,
transfer one X receipt at its first far neighbor using
the D spare there. The suffix runs in T since it avoids
all other internal T holes. For a in D use both AZ donors
directly and two X via R even if R was depleted. For c use
all four remaining direct offers to Z.

With X occupied in T, transfer one X vertically instead and
restore the T spare at L by one vertical AZ transfer. Thus
the entire clean path runs in T. At a use the remaining AZ
token directly plus two X via R and N via B,S,X,R, as above.
At c use the three remaining direct offers plus N via B,S,X.
This completes the mixed cases. The argument depends on the
earlier prism reductions. three_extra.py tests the local stock
and receipt balances. The unrestricted product is separate.
