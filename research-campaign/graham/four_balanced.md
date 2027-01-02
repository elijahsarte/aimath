# Two direct offers at every empty exit

OpenAI Codex. Informal h=4 argument in the setting of
four_almost.md. Suppose four singleton tokens have direct
offers A,B,C,C and one mixed donor sees A and B. The mixed
donor may have other gateways. These five labels are pairs,
and D also contains a spare at every nonexit other than r.

There is a delivery costing at most eight as in
four_last_singletons.md, using two C receipts and a packed
horizontal offer from the A singleton. Any extra unit of
reverse compression gives a delivery of price at most seven
in that compression. Indeed at a gateway matching A,B,C
it combines with its spare and two direct offers there.
At a far source it combines with its spare to give a new
token, giving three direct offers through one gateway or
matching an existing offer via a different gateway. Sites
at other gateways, exits or the root work immediately.
Thus T is binary with six holes.

Among the four singleton tokens alone every exit has four
offers with at least one direct, giving a D pair by rounding
as in four_triangle.md. Thus r,a,b,c are empty in T. After
removing either singleton at A or B, the same counts work
at a,b by including the mixed donor. At c at least two
direct offers and one packed horizontal offer remain. The
five-mark bypass of four_triangle.md therefore puts the A
and B singleton sources X,Y at the remaining T holes. The
independent D prefix uses the mixed token via the shared
gateway back to the relevant source.

Take the packed c route from X through a far relay R and a
gateway G. A receipt at R in D transfers with its D spare.
Since R sees G, neither X nor Y can equal R. Thus R,G have
T spares and the transfer reaches c. In D give two direct
receipts to C. The Y offer supplies a third gateway receipt
unless it also uses R. In that case send the mixed token via
A to X and on to R. Its spare at X is intact, and R cannot
be X. Two inputs at the depleted relay R again supply one
gateway receipt. Even if the mixed donor itself is R, its
original pair can be dispatched first. At least three
gateway receipts suffice for a D pair at c, finishing.

This includes the profile with no direct column of size
three, exactly one mixed donor, and no repeated gateway
offers to the same exit by one donor. Indeed any such
profile must use six of the six available direct slots.
four_balanced.py checks that count and the local transfers.

## A donor offering two gateways to the same exit

Suppose V offers two distinct gateways to c. No other donor
offers c by price six. The other four see only A or B or
both, where for an exit seen directly by just one donor we
may select a single gateway. If one of these four has two
gateways to b, all three remaining donors offer a. They
are singletons by price six and the uniqueness of the exit
at a gateway. Use one packed c route with V, and another
packed b route with the second doubled donor. Choose the
final gateway of each doubled donor to avoid the respective
packed gateway. The two horizontal relays can be chosen
different. If the c relay of the first and the b relay of
the second coincide, this shared site also offers b from
the first, and use the distinct c relay of the second.

Otherwise the four types really are A,B,AB. A common direct
offer among all four was settled by four_almost.md. If three
offer a, the fourth is a B singleton. Its packed c route
and V supply one delivery and the three A tokens the other.
Likewise with b interchanged. Thus only A,A,B,B remains.
Use the two A singleton routes to c and b respectively with
distinct relays as above. The c arrival pairs with V by its
choice of gateway. The two direct B receipts and the third
horizontal receipt give two arrivals at b. The doubled
donor's selected gateway can conflict with no b gateway
since the exits at gateways are unique. The same reasoning
handles a single donor doubling both b and c through the
four-common case. All relay spares are separate from the
injecting original pairs.

Consequently the only remaining h=4 rows have a triple
of direct offers through one gateway and at least one mixed
donor, with no simultaneous doubled gateway offers.
