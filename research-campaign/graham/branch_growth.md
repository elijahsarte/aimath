# The five-path prism criterion without a degree bound

OpenAI Codex. **Informal theorem, pending independent audit.**
Let G be a finite simple graph of order n on which n pebbles
suffice for every target. Let r have eccentricity at most three.
Assume every vertex at distance three having just one neighbor
at distance two has five internally vertex-disjoint paths of
length at most four to r. Then 2n suffices at either prism target
above r. In particular the root degree restriction of
thirteen_exits.md can be dropped.

## Reduction and notation

Use the odd test and small-hole cases of detour_capacity.md and
two_gateway_prism.md. Only h≥6 needs work. Use the original
frozen and ordinary branch tests, with the same fixed choices in
every use of a given test. Under failure one can assume **h≥11**.
Indeed relay_matching.md proves delivery if all remaining
nonflexible representatives have pairwise intersecting lists.
Any disjoint pair gives the eight extra holes of distant_pair.md.
This is a use of the proof for the current configuration, before
any graph condition on the pairs. Thus throughout the following
argument any delivery costing at most thirteen suffices.

Retain the letters E,H,D,Z,S from thirteen_exits.md, so

    D + 2Z + 2S + 2H + 4 ≤ 2E.

Here E counts exceptional branches, H the vacant far sites, D the
sum of the nonnegative doubled deficits over other branches, Z
the number of frozen multi-exit gateways that remain empty and
S the number of those with stock two. At an ordinary branch with
m single-exit gateways write R for initial exit stock plus gateway
ceilings plus direct receipts, J for shared receipts and b for
the frozen block indicator. Its doubled deficit is
d=2(m+1−b)−2R+J. A horizontal transfer costs three, using a
pair at a far source and a spare at its far neighbor to reach
a gateway. Direct units there cost at most two.

## Generate an ordered collection of sources

Start with all E exceptional branches. At each choose one local
token received at its emitter. These donors have unique shortest
paths as in detour_capacity.md. Give them any initial ordering.

Whenever possible append an ordinary branch of deficit zero not
yet selected to which some earlier source can make a horizontal
transfer via an occupied intermediate to a **single-exit** gateway.
Call the earlier source the parent and retain one witnessing route.
The parent token is local elsewhere, so does not appear in the
new branch test. Adding it forces b=0, J=0, R=m+1, the exit
empty and the augmented stocks three at one emitter and one
elsewhere by ten_branches.md. Otherwise a delivery costs at most
twelve. At least two receipts enter the emitter, so at least one
is an original local token. Choose that token as the new donor.
If it could be redirected to another single-exit gateway in the
branch it would give two emissions. It is local and has no other
branch or multi-exit alternative, so its source has a unique
shortest path. No test needs the parent to have first received
anything from its own parent. It uses only its original pair.

This stops after N additions, at most one per ordinary exit.
Call the E+N branches active. Each active test is now tight
(stock three and otherwise ones), using at most one parent.
The chosen donor belongs to the emitter, with distinct own exit
for each donor.

## Separation and far holes

Two active sources cannot be adjacent or have a common occupied
far neighbor. Send the later token through the earlier source
to the earlier emitter, using the earlier source's spare and
possibly one other spare. The three units already there cost at
most seven including a possible parent transfer. The extra costs
at most four. For the spare check argue inductively on the number
of sources. The intermediate of the earlier parent transfer is
neither the earlier source nor a neighbor of it, by separation
of those two previous sources. Thus it is not used on this path.
The later token is external to the earlier test and cannot be
the parent. Original pairs can always be dispatched first.

At most two sources touch any one vacant far site. If three do,
send the later two tokens there and relay through the earliest
one to its emitter. This costs at most five plus seven, with
the same spare check. These conclusions justify independent
choices of occupied intermediates for all distinct donors.

## Count offers without spending a pair twice

For each source take four of its short paths avoiding its unique
gateway. Each first goes horizontally and then descends via a
gateway. Within one source their four gateways are distinct.
Drop paths with a vacant far intermediate, losing at most 2H.
A path into a frozen emitter with stock three delivers immediately
by making four there. At stock two at most one path can arrive,
since two have distinct donors and yield four. Drop at most S
such paths. Label each remaining multi-exit gateway by any one
of its exits, even if the path originally used a different one.

Greedily match donors to the Z empty multi-exit gateways along
remaining paths. Set aside P≤Z matched donors for the corresponding
gateways. Any empty gateway offered by an unmatched donor now
has a reserve. In a test, include reserves only where needed.
A reserve costs three. Each reserved donor has just one assigned
gateway. For each unmatched donor give each destination branch
one point for a single offered gateway and two for two or more.
If C is the total,

    2(E+N) ≤ 2P + 2H + S + C.

Indeed an unmatched source with at least two paths left scores
at least two even if their labels coincide. A donor with offers
in several branches participates in separate tests. Within a
single branch we send it only once.

## Terminal ordinary branches contribute at most d

At an inactive exit let q count contributing unmatched donors.
Include the offered multi-exit gateways, each with its single
unit from freezing or a reserve. Each increases m and R by one,
leaving the deficit unchanged. No donor or reserve is local here.
All q transfers can be sent, one per donor. Any delivery through
this augmented test would cost at most twelve by ancestry.
Failure therefore implies 2q≤d+2. If 2q>d then b=0 and R+q=m+2
in the enlarged counts. There is one stock three and otherwise
ones. Redirecting any two-choice donor gives two emissions:
a move from the emitter leaves two there and raises a singleton
to two, and a move from a singleton gives a second emission or
raises the emitter to four. Thus with any two-choice donor
we have 2q≤d and the point count is at most d.

Otherwise the point count is q, at most d for d≥1. At d=0 even
one offer to a single-exit gateway would have activated this
branch. A transfer to an included multi-exit gateway emits there,
which suffices because R+b≥m+1 in the original branch guarantees
a previous emission, exit spare or frozen block. Thus q=0.

## Active branches contribute at most 2N in total

An exceptional branch admits no offer. An external arrival
combines with its emitter or augments it to four. An own arrival
diverts one receipt, leaving two at the emitter, and goes to a
different gateway. If a reserve is used for a multi-exit gateway,
at most one donor in the two transfers is local here, still
leaving two at the original emitter.

Consider an appended branch with donor w and parent p.
For a single-exit gateway, any unmatched donor other than p
solves using the parent transfer as well, diverting one receipt
if it is w. The parent itself can offer only the original gateway,
since any other choice redirects the parent transfer in a tight
pattern. Thus at most one single-exit point, from p.

For a multi-exit gateway, one transfer to a unit already present
or two transfers including a reserve supply an output. If neither
transfer is from w, the original branch alone supplies the other
output: it has R=m+1, b=0 and an empty exit, so some gateway
already emits. If w is used but p is not, include the parent
transfer and divert w. The tight emitter still has two units.
The only possible exception therefore uses **both** w and p,
one as the matched reserve and one unmatched. This accounts for
at most one gateway since the matched member has just one assigned
reserve. If p is matched there can be no single-exit point from
p. If w is matched and p also offers its original single-exit
gateway, the two paths from p could coexist as offers even though
only one transfer can be sent. This last overlap requires the
additional accounting below.

Allow both points in this case. Each appended branch contributes
at most two, which is sufficient because each new source adds
two to the left side. We conclude

    2(E+N) ≤ 2P+2H+S+D+2N ≤ 2(E+N)−4−S,

a contradiction.

## Verification boundary

BranchGrowth.lean and GrowthWeights.lean check the arithmetic
implications separately. Exact Python growth.py tests 2,082 failed
assignments, 2,096 redirections, 50 tight new-donor cases and
15,664 vote allocations. The graph argument is informal. In
particular the selection of donors, ordering of physical moves,
matched reserve interactions and use of the earlier hole lemmas
are not formally certified.
