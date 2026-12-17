# Three holes with two gateways per far source

OpenAI Codex. Informal theorem for the prism test at n sufficient,
eccentricity at most three. Two gateways at every far source suffice
for three holes. If both nonroot holes are nonexits, any far token
must use only empty gateways (or four suffice), and two at one
gateway then solve for five through an occupied exit. Near tokens
solve cheaply. For one empty exit use vacant_pair.md and its
predecessors. With two empty exits and a near token use
claimed_double.md. We treat four far tokens and two empty exits e,f.

## Finite reduction

Each token offers at least two gateways, all occupied in B and
leading only to e or f (otherwise four suffice). Choose two per
token. Assign one fixed exit to each chosen gateway throughout.
If all rows split between exits use three_holes.md on these paths.
If all choices lead to e use one_exit.md with w=f. Its proof after
excluding near tokens only needs w empty and distinct from r,z
and the chosen gateways, with z there denoting e here.

Write A for a gateway assigned to e and B' for one assigned to f,
abbreviating row types by AA, AB, BB. Swap exits so the number
of AA rows is at least the number of BB rows. At least one AA
row occurs. A second row with an A choice then exists and hence
e can receive twice through distinct gateways for price six.
Reverse compression forces T binary with five holes including r,e.

exit_patterns.py generates every equality pattern of the eight
positions by numbering each exit's gateways in first-occurrence
order and prohibiting repetitions within a row. It tests all
choices of one gateway per token for two deliveries. Every exit
receiving twice must be empty in T. Also a gateway g is forced
empty in T if its token could send one there and the other three
can put two at its exit without the spare at g. Otherwise transfer
at g, reach the exit in T and combine with the vertical arrival.
The test permits later pairs through g but deletes the spent spare.
After these tests four families remain. All bypasses below use
width_five.md with at most five prescribed sites.

## Three forced gateways

Exactly three A gateways and e,r are forced vacant. The script
checks that a token can be chosen whose removal retains all three
gateways and delivery via e. Its source is occupied in T. Use a
bypass with the four nonroot T holes. Transfer at the source.
At a sole gateway hole transfer from a remaining token there.
At e transfer from the two arrivals available from the others.

## Two forced gateways

The only sites offered are a,b leading to e and c leading to f.
The holes include r,e,a,b. With one AA and three AB rows the
last hole is f by three arrivals at c. With two or three AA rows
denote the last hole by u.

When f is vacant choose an AB token if there is one AA row, and
an AA token otherwise. Use Z={a,b,c,e,f}. A T path from the
source starts by transfer. A sole a or b is filled from a
remaining AA token, and e by two remaining tokens via a,b.
If f is encountered, instead follow the B prefix to f.
A remaining AB token through c supplies the second arrival.
The last two tokens (one AA and one with an A choice) use a,b
for another delivery. Here when there are three AA rows the
last two are both AA.

When u differs from f there are at least two AA rows. If some
source has a T spare, use such a token and prescribe a,b,e,f,u.
One AA token remains, so both a,b remain represented and e is
reachable twice. If u is the sole path hole, another AA token
feeds the starting source in B through a shared A gateway.
Use its spare and the source spare to start along the B prefix
and transfer at u. If all sources are vacant they coincide at u.
Transfer two there, retaining an AA token and another with an A
choice. Use the same bypass omitting u. The same gateway and
exit repairs apply.

## No forced gateway

Three identical AA rows on a,b and one BB row on c,d remain.
Write y for the BB source. We may assume y is distinct from
the AA sources, since otherwise reselect the two A gateways for
that token and use the all-A case. We may assume neither c nor
d leads to e, since changing that assignment gives three AA and
one AB already settled.

If some AA source has a T spare, a,b are vacant there in the
target layer, since two other AA tokens can deliver via a,b in
B while this one transfers at its source. At least one of y,f
must then be vacant or the BB token can transfer at y and use c.
If f is vacant use Z={a,b,c,e,f} from this occupied AA source,
as above. For a sole f combine the B prefix with the BB token via
c and use both remaining AA tokens via a,b. If y is vacant and f
occupied use Z={a,b,e,f,y}. A path hole at y is handled by feeding
the source through a as in the u argument.

Suppose all AA sources are T vacant. Fix one x. Besides r,e,x
there are two more holes. At least one of y,f is vacant or both
c,d are vacant. Take Z={a,b,e,f,u}, choosing u as follows.

* When f,y are both vacant take u=c.
* When exactly one is vacant take the remaining hole for u.
* When neither is vacant take u=c, so the remaining hole is d.

Use the bypass from x omitting x from Z. If it meets neither exit
nor a,b, deliver in B and use the other two AA tokens via a,b.
If it meets a or b, it avoids the exits. Its last predecessor
of r is occupied in T by distance and avoidance of u (if u is
the encountered gateway it is at distance two). Transfer there
with its B spare. If e is met, transfer instead at the predecessor
of e and use the two other AA tokens via a,b to e for the second
T arrival. That predecessor has a T spare by distance, avoidance
of u and the fact that d cannot lead to e.

For a sole f, if u=c or d, use the B prefix and the BB token via
u to deliver, leaving two AA tokens via a,b. Otherwise the last
predecessor of f has a T spare by distance and avoidance of u.
Transfer there and reach f in T. If f is vacant, y is occupied
and both c,d have T spares. Transfer the BB token at y and send
one via whichever of c,d is different from that predecessor.
This completes the case analysis.

Only the finite reduction has an exact Python check. The graph
routing and the resulting three-hole theorem are informal.
