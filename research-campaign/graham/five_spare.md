# The vacant gateway sees an occupied exit

OpenAI Codex. Informal h=5 lemma under five_isolated.md. Assume
the three empty exits are accompanied by one vacant gateway Z
whose exit is occupied. Each other gateway is occupied and each
far site has a spare. Exclude price seven.

At most one token can send directly to Z by price five. If such
a token exists, no other donor can offer Z horizontally either,
by price six. All other short routes end at an empty exit.
Call a direct offer through an occupied gateway live. Isolate
one column per near token and one for each token having two
live gateways to the same exit. These columns are distinct:
another direct offer there solves by price six. Every remaining
column can hold two direct tokens at most and uses a common
gateway. At most one token is missing a live offer, namely a
token seeing only Z (near tokens already count as isolated).

The slot count of FiveSpare.lean leaves the following possibilities.
One isolation would force a missing token and four singleton
tokens on two other columns. Each such singleton has three
packed routes. It cannot use Z since the missing token sees Z.
Nor can it reach the isolated column since the near or double
offer combines for at most seven. This is impossible. With no
isolation at least five live incidences occur, so every empty
exit has a designated gateway. Every horizontal offer to that
exit must hit its gateway by price seven with a direct donor,
since the singleton's own direct path is in its packing.

## No token sees Z directly

The live profile is A,A,B,B,C,C. Each singleton has alternatives
to two distinct other gateways among A,B,C,Z. Use the quotient
argument of five_network.md. In addition to delivering via two
ordinary targets, one can use a single ordinary target with three
receipts and Z with two receipts, leaving one unused token. The
latter transfer uses the spare at Z's exit. There is no transit
through Z. Exact five_spare.py checks 216 patterns in 1,117
quotient states.

## One token sees Z directly

If this token also has a live gateway the profile is still
A,A,B,B,C,C. Place the special token last and do not require
alternatives from it. Every other token reaches both other
ordinary gateways. If it sees only Z, the remaining five have
profile A,A,B,B,C or A,A,B,C,BC. Now the special donor offers
two distinct ordinary gateways. Every other singleton sees both
others and the mixed donor needs only its direct choices.

Ignore Z completely in these networks. For a special donor with
only Z, the direct tuple is empty. It cannot be a relay to any
ordinary gateway. For a special donor also seeing C we permit
all identifications consistent with C, even if seeing Z would
exclude some. This only enlarges the search. Exact five_spare_one.py
checks seven cases and 19 quotient states. All pass with ordinary
targets. The network reduction and graph proof remain informal.
