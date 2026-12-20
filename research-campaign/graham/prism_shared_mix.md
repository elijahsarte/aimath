# Mixed inputs at an occupied two-exit gateway

OpenAI Codex. Informal completion of the three-empty-exit
case at h=4 for an occupied gateway G with exactly two
exits a,b. Assume at least one far token sees G.
Require a packing only from far sites with a unique shortest
path, of three internally disjoint paths of length at most
four including the shortest. Thus the distinguished token
needs no alternative. Use the prism test of three_paths.md
with holes r,a,b,c.

Let d count tokens seeing G. Use prism_shared_four.md for
d at least four. Otherwise there are at least two outside
tokens. They cannot be near claims on a,b or see a gateway
to a,b, since a direct G offer matches for at most six. An
occupied exit solves cheaply too. Thus all outside tokens
see only c. A near claim or two gateways to c would match
another outside offer. Consequently all outside tokens are
far and see just one common gateway C to c. In particular
C has no other exit.

Each outside source has two packed alternatives to a,b,
each via a far relay and a gateway. Indeed a route to an
occupied exit solves for at most five. The two alternatives
avoid C and each other internally, so at least one avoids G.
For d at least two a route avoiding G also avoids all G
donors as relays. Otherwise such a donor sees another
gateway to a,b, matching a distinct G donor for six.
No outside donor can be a relay because it sees only C.

With d=1 send an outside token by its alternative avoiding
G, matching at its exit via G. Three outside tokens still
solve through C. With d=2,3 one of C,G has three direct
inputs, giving price seven. Hence T is binary with six holes.

## Three inputs at G

The T holes include r,a,b. At least one of c,C is a hole,
by a vertical transfer at C. Suppose an outside source y
has a T spare. If c has a spare, transfer at y and send
to C in T. The second outside token transfers a receipt
at C in D. This solves through c.

So c is a T hole. Both alternatives from y have to meet
a T hole internally. Otherwise transfer at y and follow
in T, matching via three direct inputs at G in D. This
accounts for the last two holes, one blocker per path.
The other outside token stands at a T spare too, since
its source cannot be a blocker. Its alternatives must
therefore also use both blockers, one each.

Take the blocker on an alternative from y avoiding G.
Transfer at y and follow the chosen path in T as far as
this blocker. Follow the other token's route to the same
blocker in D and transfer there. This prefix cannot use
G, since the blocker is either the first relay or a gateway
other than G. Continue the chosen route in T and match
via the three G inputs. Even coincident sources work since
only one token travels the prefix in T.

Thus both outside tokens stand at T holes. At least one
of the two alternatives from y has no internal T hole
since only one blocker is affordable beyond r,a,b,y and
one of c,C. Transfer at y, then send the other token via
C back to y in D and transfer with its spare. For coincident
sources just transfer twice there. The two T units at y
can follow the clear route and match via G.

## Two inputs at G

Here T holes include r,c. Even after removing either G
token a D pair can be made at either a or b. Use one direct
G offer and all three outside offers to that exit. Each
relay with k inputs gives at least the ceiling of k/2
receipts to gateways, choosing any of its offered gateways
to that exit. Thus there are at least three gateway receipts
including the direct one. The same rounding at gateways
gives two arrivals. Therefore a,b are T holes too.

Every G donor stands at a T hole. Otherwise transfer at
that source and follow the bypass marking all nonroot T
holes. Stop at the first exit. If the sole T hole is there,
it is either a,b,c with a complementary D pair as above,
or an occupied D exit. At any sole hole outside a,b,c
duplicate the prefix by the other G donor via G back to
the chosen source in D, erasing loops. All prefix sites
including the hole have D spares. Transfer there and
continue. Without a hole the bypass already solves.

If an outside site y has a T spare then both its packed
alternatives need blockers as before. Indeed two G inputs
and one other outside offer at the chosen exit match in D,
even if that offer also uses G. Thus the last two holes
are both blockers. One is a G donor x, necessarily a far
relay adjacent to y. In particular C has a T spare. Now
transfer at y and follow C in T to c. The token at x sends
to y and via its D spare to C. With two other outside inputs
this gives the matching pair at c.

Hence all outside sites are T holes as well. There is a
single such site y distinct from the sole G donor site x.
Transfer two outside tokens at y. Its alternative avoiding
G avoids x too and runs through T spares. Two direct G
inputs and the last outside offer match at that exit.

Run python3 -B prism_shared_mix.py for the local finite
checks. Bypass existence and the graph proof remain informal.
The exact audit checks 960 first-row blocker choices,
30720 common relay and 23040 common gateway transfers,
1728 retained offer lists, nine returns to C and five
vacant-source routes.
