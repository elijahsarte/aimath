# Single live column with four Z-only tokens at X

OpenAI Codex. Informal reduction continuing four_same.md. Assume
at least one live donor is a singleton, and Z is **empty in T**.
This settles the concentrated subcase under that hypothesis.
Continue to exclude price seven. We have the T holes r,a,b,c,Z
by the direct Z delivery and five horizontal offers at b.
Both live paths via A are blocked in T, since transferring one
live donor via A leaves four horizontal and one direct offer to A.

## X empty in T

The last hole Y is A or hosts both live donors. Use the
three-pair base experiment and the replacement rule of
four_dual.md, with base holes r,a,b,c,Z,Y. For an empty first
exit copy the clean path in T with two X tokens and replay in
D using two X tokens plus a live donor via A,R,X. Here R is
the packed relay from X to A.

If the first exit is occupied in D take a simple path to it.
When it avoids Z, send one X token along it. The three remaining
X tokens need an extra receipt at Z. To ensure disjointness,
consider a reverse path from L via A,R,X. If this meets the
chosen path before X, splice at the first meeting, starting
from L and leaving all four X tokens to send directly. Otherwise
use the reverse path to provide the fourth receipt. If the
chosen path passes Z, use the suffix from Z. If it hits Y,
start at Y using a live pair or its receipt via the spare at A,
then use four X tokens at Z. Otherwise send four X tokens to Z
and transfer twice there, using the suffix entirely in T since
X cannot recur. This covers occupied exits.

## X occupied in T

One X vertical move along a clean path can be supplemented
in D at any empty exit. For a use both direct offers and the
three horizontal ones. For c use three X moves and one reverse
live path. For b use the two singleton offers if available.
Otherwise the mixed donor L supplies a fifth horizontal input
by L,A,R,X,S with S the b relay of X. If R already serves b,
including as the singleton's relay, enter R instead via A.
If L=R start directly along X,S, preserving the X spare until
the transit. These are the same five-input estimates used in
four_dual.md.

It follows that both packed alternatives are blocked, say at
I in {R,A} and J in {S,B}, with B the occupied b gateway of
the chosen packed path. If I=R then the live donors must both
be at holes since A has a T spare. A live donor cannot be B.
If one is R, transfer one X token vertically and on to R,
and that live token vertically at R. The T spare at A gives
an arrival at a, while the remaining three X and one direct
token supply three receipts at A in D. If neither is R, both
are at S. But S sees B, contrary to the single live column.
Thus I=A.

Apply the three-pair test in four_barrier.md with A left
occupied and Z,J empty. Its reachability assumptions hold:
a clean path gives the vertical solution above and each blocker
can reach an occupied exit along an unblocked suffix by the
transfers of occupied_source.md. Namely A costs one X token
and L, J and Z cost at most three X each. The suffixes avoid
the interiors of the packed prefixes by the clean-path test.
With two distinct blocker outputs one comes from A, so these
costs fit simultaneously. With both from A use three nondirect
prefix transfers and the live donor to supply four T units at
A. Follow both suffixes in T. This concludes the reduction.

The remaining case in this note is Z occupied in T. Then X
must be empty there by the three direct plus one reverse route.
No such case is counted as solved here.
