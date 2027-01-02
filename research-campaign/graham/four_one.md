# Four holes and one empty exit

OpenAI Codex. Informal prism argument under the two-gateway
hypothesis of two_exit_width.md. Write e for the sole vacant exit
and a,b for the other vacant nonroot sites. With no vacant exit,
five tokens would each require two of the three nonroot vacancies
without repetition, impossible. Here exclude all packets costing
at most six. A near claim would force every far token to use a,b
only, and two via a combine with the claim for six (or solve for
five via an occupied exit). Thus all five tokens are far.

If live gateways occur at two distinct tokens, they must coincide
at one site g, leading to e. A single token with live choices may
have two. First consider rows for which we can select two gateways
per token from a,b,g. All repeated vacant gateways lead to e by
the five-pebble exclusion. Say a path is ordinary when its interior
avoids r,a,b,e and also g when selected.

## All rows ab

An ordinary path to r solves since four other tokens remain.
If an ordinary path to e and an ordinary suffix from a or b to r
both exist, use one token for the path and two to start the suffix,
with two more to match the arrival at e. If they intersect, splice
for an ordinary root path instead. In the absence of paths to e,
there are two disjoint-interior suffixes from a,b by the same
two-unit flow as in exceptional_f.md. Indeed a bypass with marks
a,b,e and a proposed transit cut can only meet a or b alone and
then gives such a suffix. Four tokens start both. In the absence
of suffixes use a three-unit flow to e with five injections. A cut
of capacity two cannot block it, since deletion of up to two
tokens and up to two transit sites leaves a bypass with those sites
and a,b,e marked. Omit a selected source itself when marking.
The three arrivals plus two more tokens through a give four at e.

## Mixed rows

four_one.py tests all 18 nonconstant multisets of ab,ag,bg. It
checks that a suffix from g or a repeated gateway can be started
and another delivery made with the same five tokens. It also
selects three tokens giving a delivery through e, so a path
to r from either remaining token solves. In fact after removing
any one token, the four remaining can deliver by pairing them
and using shared gateways. Thus exclude all ordinary root paths.

If a vacant gateway occurs just once, the other four tokens all
use g and the other vacant gateway. Choose two of those four for
the flow to e. A bypass from either through only the rare site
can use its prefix to that site and the exceptional token to
start the suffix. The remaining three via g solve again. Thus
the two-unit flow with marks a,b,g,e and one proposed cut site
gives two arrivals at e. The remaining tokens include two regular
ones and the exceptional one. They can deliver via g if all
three use it, or via the other vacant gateway using one regular
and the exceptional token plus one via g.

When no vacancy is rare choose the two tokens complementary to
the verified delivering triple. The same flow applies directly.
A lone token with two live choices and four ab rows can instead
be set aside. Select just one live gateway g for it, and mark
only a,b,e,g. Exclude ordinary suffixes from a,b by spending two
regular tokens there, then two regular via a and one exceptional
via g. A suffix from g starts with the exceptional token leaving
four regular ones. Ordinary root paths solve by the same counts.
Thus any two regular tokens can use the same flow to e, leaving
two via a and one via g.

## All rows ag

The case bg is symmetric. Three tokens through g give price seven,
so T is binary with six holes including r,e. Sending all five
tokens to g forces g vacant in T by the same vertical argument
as in transit_cut.md. An ordinary root path solves with three
other tokens via g. A suffix from a uses two tokens, leaving three
through g. A suffix from g takes one and leaves four via a.
If b has no ordinary suffix to r, the two-unit flow to e works
because a bypass meeting just b would give such a suffix.

Otherwise fix a suffix from b. Use the two-unit flow to {e,b}
with marks a,b,e,g. Both arrivals at the same site solve with
three remaining tokens via g, using the suffix if necessary.
Hence take one path P to e and another Q to b, disjoint in transit.
The suffix cannot meet either prefix before its terminal or an
ordinary root path results. Write w for the predecessor of e on P.
It must be T vacant since transfer there uses one token and
three others via g suffice. It is not a source by distance.

If a is T occupied, one token at a T-occupied source (or two
coincident tokens) can reach e in T via a, leaving three via g.
Such tokens exist since only two T holes remain beyond r,e,g,w.
Thus a is vacant too. If any token other than the P token has
a T-occupied source, transfer it there and send one to g in T.
Another token and g's D spare transfer there and send one to e
in T. Use P and two tokens via a to send two to e in D.
Otherwise the other four sources coincide at the last vacancy.
Transfer two there and follow Q and the suffix in T. The path
avoids w because w is an internal transit on P and cannot be a
source. Every site after the start and before r is occupied in T.
This finishes the case.

The allocation checks in four_one.py are exact. The graph proof
is informal. Only four holes and two vacant exits remain for
the two-gateway theorem.
