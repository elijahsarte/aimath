# Five ordinary donors beside a vacant two-exit gateway

OpenAI Codex. Informal lemma under three_paths.md. At h=5
suppose the D holes are r,a,b,c and a gateway Z to two of
these exits. Exactly one token sees only Z, at a far site P.
Require three internally disjoint paths of length at most four,
one shortest, only at far sites with unique shortest paths.
Then the prism test succeeds.

## Reducing the offers

Exclude price seven or less. The five ordinary tokens have
near or live offers. No ordinary donor also sees Z. Indeed
at most two tokens can offer the one exit missed by Z, so
a distinct ordinary donor could match at another exit using
the two Z inputs. Every occupied gateway offered by a donor
has just one exit. Otherwise at most two ordinary tokens see
that gateway and no other token can use either exit through
another gateway or a near claim. Three remaining tokens
cannot fit on one exit.

A near or double claim isolates its exit. The remaining four
tokens fill two doubled columns with singletons having
unique shortest paths. Their packed alternatives to the
isolated exit must use Z by price seven, and the alternatives
to the opposite doubled column use its designated gateway.
Split two donors as in five_claim.md. If the two relays
coincide, the other donor takes that relay to the first
destination, leaving the first donor its own alternative.

Otherwise the five ordinary tokens are A,A,B,B,C or
A,A,B,C,BC up to permutations. Each singleton has two
packed alternatives via distinct other gateways from
A,B,C,Z, covering both remaining exits. As in
prism_three_free.md, use prism_double_hub.py when any
alternative uses Z. Allow just its actual two exits to
match a single ordinary receipt. The last token has just
Z, with no relay labels. The finite check uses the quotient
recursion and integral routing of prism_double_hub.md.
Exchanging Z's exits, there are two positions for the
exceptional column in each profile.

## The ordinary triangle

With no Z alternative, all ordinary singletons offer all
ordinary gateways. Use the mixed argument or triangle
forcing of prism_three_free.md. Both go through unchanged
since excluding T spares at both P and Z needs only one
exit at Z. Indeed transfer at P, follow Z in T, and match
at that exit by three ordinary receipts at its gateway in D.
These use the ceiling count at horizontal relays. Neither
P nor Z can be a relay to an ordinary column.

In the remaining triangle write X,Y,W for the mutually
adjacent sources with two, two and one tokens respectively,
and A,B,C for their unique gateways to a,b,c respectively.
This renames the exits without specifying which two Z
reaches. The T holes are r,a,b,c,X,Y and one of P,Z.

No path from X,Y,W to Z before an exit avoids both A and B.
Start the suffix at its last site among X,Y,W,C. Send
one token along that suffix, using W's token and the C
spare when starting at C. P supplies the second Z input.
Match at a direct column reached by Z, leaving both tokens
of a doubled column whose gateway is distinct from the
match. Indeed with an X start choose either a or c reached
by Z and retain the Y column. The Y case is symmetric.
With W or C choose either a or b reached by Z and retain
the other. Send the remaining third token through the
retained source spare. The resulting three receipts with
the gateway spare give a second delivery. This also
excludes a path to P avoiding A,B and all exits, by
appending the edge to Z if necessary.

## Restoring a single spare

In D we may always restore the Z spare by sending P's
pair there. In particular any path from the triangle to
an occupied first exit gives a delivery. Start at the last
mark among X,Y,W,A,B,C as in five_triangle.md, restoring
Z if needed. Four tokens remain to solve at a doubled column
different from the starting column.

Any path from the triangle to first exit a or b uses A or B.
Otherwise it avoids P,Z as shown above. Start at the last
mark among X,Y,W,C. The final predecessor is a gateway
outside A,B,C,Z with a T spare. Transfer at that predecessor
from D, using its D spare. At the intended gateway in D
there remain four offers including at least one direct.
The source spare there is still unused. Three receipts thus
give the match by transfer at the exit.

Put singles everywhere off r,a,b,c,A,B in the base graph
and add two pairs at X and one at Y. The mass is n. Use
the first pair on an exit as in transit_cut.md. At a or b
both arrivals would require a merger at A or B, thus at
least four original pairs in all. Occupied exits were
excluded above. The pair is therefore at c. Replay in D
after sending P's pair to Z. Its restored spare is available
even on a route through A or B. The initial stocks dominate
the entire base experiment while still reserving W's pair.
Transfer this pair at W and follow C in T to c, matching
by transfer of the replayed pair at c. This avoids needing
to force the C gateway in the base solution.

Run python3 -B prism_five_one.py. Exact Python checked 118
plain and 58 mixed lists in 906 quotient states, four lists
without Z alternatives, nine last-source choices, three base
splits and two replay stocks. The graph proof is informal.
