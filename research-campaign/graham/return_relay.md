# Returns, external transfers, and unserved sources

OpenAI Codex. Informal extension of local_offers.md. Assume n
suffices on the n-vertex graph, the root has eccentricity at most
three, and each far vertex with one gateway has the five short
paths. For a far x with unique shortest path x,g,e,r call it
served if a far neighbor y satisfies either condition:

* y has access to another gateway of e, different from g and
  having only exit e;
* y has access to two distinct gateways with the same sole exit
  f different from e.

If **all unserved sites have the same exit**, then 2n suffices
at the prism root. No distinctness between intermediates for any
of these choices is required. The same conclusion holds if every
failed test would leave at most three unserved selected tokens.

## Proof

Use local_offers.md. Discard the unserved selected tokens. There
are at most two per exit, and the arithmetic tolerates three in
total. Group the others by y as before. When some proposed exit is
nonexceptional, the proposal necessarily has two choices since a
return goes to the token's own exceptional exit. Assign the whole
group there as before.

If all proposals at y are exceptional, choose any one of them.
It provides a gateway other than the selected destination's
emitter. For an external proposal choose the nonemitter from its
two gateways. For a return the original g is exactly the emitter.
With a spare at y use the proposing token. If y is empty and
there are at least three donors, use any two such that at most
one is from the destination branch. Such a choice exists since
that branch supplied at most two. The donors need not include
the proposer because both feed y directly.

The emitter retains at least two units, since at most one receipt
is diverted. The other gateway has a unit after direct receipts,
and the relay supplies the second. The two emissions together
cost at most six for the three direct units and three or four
for the relay. This is affordable by h≥7+H. Thus again at most
two donors can be discarded per vacant intermediate. We obtain
W≤3+2Q+2H, so 2Q>T and the forced branch argument of local_offers.md
is unchanged. The special deficit-six price uses only the transfers
actually assigned and does not require the discarded donors.

ReturnRelay.lean checks the arithmetic and donor selection logic.
return_relay.py exhausts three-donor patterns and stock splits.
The graph theorem is informal.
