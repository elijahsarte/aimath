# A three-hole requirement among the six marked sites

OpenAI Codex. Informal necessary condition in the remaining h=6,
E=L=2,k=1 case of six_dense.md. The two exceptional gateways start
empty and have three local receipts each. Each donor offers the
other exceptional emitter and the remaining ordinary empty exit.
The latter is forced as in six_dense.md to have a single emitter
with a spare and one local receipt. That donor must offer both
exceptional emitters. These destinations are forced since any
different gateway has a spare and combines with a prior output
for at most eight. Use one representative x_i per group and let
g_i be the corresponding emitter. The representatives are distinct
by uniqueness. Write h_ij for the occupied intermediate of x_i's
transfer to g_j. It may be x_j, but no other representative since
it sees g_j. It is a far vertex. Within each row the two h differ.

A delivery at price nine exists by sending a fourth receipt to an
exceptional emitter. Thus prism_helpers forces the exact opposite
layer and a binary target layer T with eight holes. They include
the root and the three exits. Indeed even the ordinary emitter
can receive four units from its spare, its direct receipt and
transfers using three external pairs, giving two at its exit.
Either exit pair can move vertically to combine with a T spare.

## Vertical tests

For a fixed j retain direct receipts and send every external token
via its chosen intermediate to g_j. At an intermediate receiving
q, the spare gives ceil(q/2) receipts. Thus for M remaining
external tokens the total is at least ceil(M/2). Spending one
intermediate spare in advance still leaves at least floor(M/2).
Direct pairs leave first. We want four units at g_j in the
opposite layer to send two vertically and make four in T.

If g_j is occupied in T then x_j and both h_ij must be empty in T.
Otherwise send a direct pair vertically at x_j and along its edge,
or send a pair from x_i to h_ij and use its spare to go vertically
and then onward via the T spare. Either option gives the missing
unit. The base stock including direct receipts and the external
token count are (3,4) or (2,6). Removing one direct token or one
external token and one intermediate spare leaves the required four.

If g_j is empty in T, consider x_j when occupied there and every
h_ij for which both x_i and h_ij are occupied there. Two distinct
such sites suffice. Send vertically at the corresponding sources
and follow the edges in T. The sources are distinct and no source
spare is reused since a representative intermediate can only be
x_j and we use distinct last sites. This spends at most two tokens
with at most one direct token, leaving four at g_j as before.

## Exact reduction

six_target.py enumerates 500 equality patterns of the six h_ij,
using restricted growth strings for labels other than the sources.
For each it considers all subsets of up to four further T holes
on the indicated sources, gateways and intermediates. Of 129,410
cases only 882 survive the two tests. All have at least three
holes among the six x_i,g_i. Only 29 patterns use just three
marked holes in total. These tests apply to every choice of the
representatives. They are necessary conditions, not evidence that
any survivor is actually unsolvable. SixTarget.lean checks the
receipt arithmetic only. The graph proof is informal.
