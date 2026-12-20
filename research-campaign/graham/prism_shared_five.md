# Five donors at an occupied gateway without alternative paths

OpenAI Codex. Informal lemma. Use the prism test of three_paths.md,
with h=4 and three empty exits a,b,c. Suppose the five tokens
are far and all see an occupied gateway G reaching a and b.
Then the prism test succeeds. No donor needs a packing or even
an assigned alternative route to c.

Three direct inputs to G with its spare give a price-seven
delivery. Thus failure forces T binary with six holes including
r. Both a and b are T holes since either could receive two
in D. So is G because all five inputs and its D spare transfer
three vertically there, enough to solve with any T spare.
No path from a donor to its first exit can end outside a,b,c.
It would deliver in D, leaving four direct inputs to G for
another delivery even if the G spare had been used.

## The base experiment

As in four_universal.md use a configuration in the base with
holes r,a,b,c,G,J and singles elsewhere. The site J will be
chosen below and is distinct from the first five. Add three
pairs from the original five, giving n pebbles. Use the
ancestry of transit_cut.md up to the first pair on an exit,
which must be a,b or c. The two arrivals together use at most
three initial pairs. Therefore at least one arrival travels
along a clean path from a donor. Each internal site on that
path had an initial spare, though its starting point need
not have had one.

Replay the two arrivals in D and transfer the pair vertically
at the exit. The other two donor tokens, called the reserves,
remain intact, as do the extra D spares at G,J. These statements
hold even when several tokens start at one site. A second T
arrival there will solve.

## If c is a T hole

Take J to be the last T hole. Reserve one token at J if any
and one outside J if any, filling the two reserves arbitrarily
when all or none are at J. This fixes the three pairs for
the base experiment. Let x start the resulting clean path.

If x=J, transfer the reserved J token there. Send the other
reserve via G in D back to J and transfer with its spare.
Thus T has two units at J. The same operations work if both
reserves were at J since their dispatches require no spares.

If x differs from J, some reserve stands at a T spare. Transfer
there. If its site lies on the clean path, simply follow the
suffix in T. Otherwise go on to G in T. The other reserve goes
directly to G in D and transfers with its spare. The two T
units at G send one back to x, which has a T spare. In all
cases the clean path or suffix in T gives the second arrival.
Its interior avoids both G and J.

## If c has a T spare

Each path from a donor to the first exit avoiding G ends via
a gateway with a T hole. Otherwise transfer at the gateway
with the D spare, continue to the exit in T and either solve
through c or match via three other direct tokens at G in D.
Thus both remaining T holes must be gateways. Indeed if at
most one were, mark that gateway if present along with a,b,c,G
on the bypass of width_five.md. The sole allowed mark is the
first exit, contradicting the required predecessor.

In particular every donor has a T spare. Use any three donors
in the base experiment and either of the two remaining T
holes as J. At c a single transfer solves. At a or b use the
reserves to put two T units at G, by one vertical move at a
donor and one at G as above. Send directly to the same exit.

Run python3 -B prism_shared_five.py. The exact local audit
tries all 52 donor partitions and every location of J relative
to their sites. It contracts clean transit sites and enumerates
the possible ordered donor visits on the clean path. It checks
4152 suffixes, 1734 routes via G and 1233 vacant starts, plus
the three residual gateway counts. The base experiment and
graph proof remain informal.
