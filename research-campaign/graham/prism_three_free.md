# No short-path assumption at three-exit gateways

OpenAI Codex. Informal strengthening of prism_four_free.md.
Suppose n pebbles suffice at every target in a simple n-vertex
graph, and r has eccentricity at most three. Require three
internally disjoint paths to r of length at most four, one
shortest, **only** at distance-three sites having a unique
gateway with at most two exits. Then 2n suffice at either
prism target above r.

Use D, T and h as in prism_four_free.md. An unpacked donor P
has only one gateway Z, with at least three exits. The extra
unit of four_last_singletons.md at such a site is harmless.
With all three of Z's exits empty, they are the three ordinary
columns and Z differs from at least one of their assigned
gateways. Match the extra pair via Z at that column for six
in the reverse compression. Otherwise use an occupied exit.
Thus only original donors matter, and only at h=3,4,5.

## When Z sees an occupied exit

Use prism_four_free.md. At h=3 the only change concerns a
possible pair of T spares at P,Z. If Z sees the empty exit a,
send P vertically and follow via Z in T to a. Two ordinary
tokens at distinct gateways supply a pair at a in D, solving
by transfer. Otherwise all three or more exits of Z are
occupied in D and its three-hole count applies.

At h=4,5 with at most two empty exits a different unpacked
singleton cannot see an occupied gateway, since such a
gateway has an occupied exit. A vacancy leading only to
empty exits cannot support an unpacked singleton. These
are the only exclusions needed in those arguments. At h=5
with three empty exits no other direct donor sees Z. No
ordinary singleton can see a three-exit gateway since it
would match another token at a different assigned gateway
or a near claim. Indeed a gateway reaching all three exits
would have to serve all five ordinary tokens alone, giving
price seven. Thus the ordinary packings there remain available.

## When all exits of Z are empty

At h=4 or with Z occupied use the corresponding cases in
prism_three_exits.md. They use no packing at Z. In particular
with four empty exits at h=5 the two direct slots at Z and
two at the remaining exit cannot fit the six donors.

This leaves h=5 with Z vacant and the three empty exits
a,b,c adjacent to Z. The live-offer argument there leaves
either six Z-only tokens or one Z-only token P and five
ordinary tokens seeing no Z. A direct Z offer here means
a token at a far site adjacent to Z.

### All six Z-only

Four direct inputs at Z put two at any of the empty exits.
Price eight forces T binary with seven holes. Among these
are r,a,b,c and Z. Indeed with a T spare at Z, one token at
a T spare or two at the same T hole can send vertically at
their source then onward through Z to a in T. Four others
supply a pair at a in D. Six distinct source holes cannot fit.

No path from a source to its first exit can end at an
occupied D exit. Otherwise follow it in D, starting with two
tokens at Z if encountered, leaving four for Z again.
Write I,J for the two remaining T holes. If some source x is
one of I,J use the bypass of width_five.md from x with marks
a,b,c,Z and the other hole. Its sole mark is the first exit.
Send one x token in D to the first neighbor and transfer
there with its spare, reaching the exit in T along the clean
path. Four other tokens at Z provide a pair there in D.

Otherwise every donor site has a T spare. If two are distinct,
transfer one token at each to give two units at Z in T.
Then four direct D inputs supply the matching pair at a.
So all six tokens are at x. Use the bypass again marking
a,b,c,Z,I. It may also visit J. Start one token vertically
at x and follow the path in T. If J intervenes, follow the
same prefix in D with another token, then transfer at J
with its D spare. This restores the missing T unit. Four
tokens remain to match the arrival at whichever exit was
reached. The two traversals spend spares in different layers.

### Five ordinary tokens

Use the claim elimination of prism_three_exits.md. It needs
only the ordinary packings. In the absence of a claim the
ordinary profile is A,A,B,B,C or A,A,B,C,BC. Each ordinary
singleton has a gateway with a single exit by the matching
argument above. Its two horizontal alternatives therefore
lead to distinct other gateways from A,B,C,Z. We require
no alternative from P.

Run python3 -B prism_three_free.py. Whenever at least one of
the chosen alternatives uses Z, the quotient flow of
prism_double_hub.py works unchanged. Even restricting Z to
match a,b suffices. The direct tuple at P is just Z, with
both horizontal labels absent. All other source gateway
tuples are exact, including BC. Coincidences with a relay
at P are allowed if that relay offers Z. The proof that
the branching covers every quotient and that integral
routes lift is that of prism_double_hub.md and five_network.md.
The check passed 242 plain and 80 mixed lists in 1423
quotient states.

In the two remaining lists every ordinary singleton offers
all three ordinary gateways. Apply the triangle forcing of
five_triangle.md or the mixed argument of five_isolated.md.
Here are the details replacing the reserved arm. Price eight
uses both direct A tokens and one horizontal offer there.
Thus T has seven holes including r,a,b,c, since each ordinary
gateway has at least three available receipts. At least one
of P,Z is a T hole by a vertical transfer from P via Z paired
with those ordinary receipts. Neither is an ordinary relay.
The two other holes suffice in the mixed argument only at
B,C. The B singleton goes vertically toward A, matched by
the two direct offers and C's horizontal offer in D.

In the plain case the doubled columns force source holes
X,Y as in five_triangle.md, yielding a triangle of ordinary
sources X,Y,W with direct gateways A,B,C respectively.
No path from this triangle to a first exit can visit Z.
Take the suffix from its last ordinary source or gateway
before Z. One token from that column can send along this
suffix to Z, sharing no other ordinary marked sites. P
supplies a second unit at Z. Keep one doubled column
different from the starting column. Use a direct token
of the third column to match the Z output at its exit.
The retained doubled column has both direct donors, its
gateway spare, and a third token reaching the gateway via
the doubled source's spare, giving a second delivery.

This also excludes P before a first exit, since it sees Z.
Now use the ordinary triangle argument of five_triangle.md
with the predecessor correction of five_audit.md. The base
test restoring a spare at Z cannot use it before the first
pair on an exit. The resulting three disjoint inputs at C
and the vertical transfer from W solve as there.

The script also checks the six choices of last mark and
4984 source and hole positions. These finite checks leave
the graph proof and its dependencies informal.
