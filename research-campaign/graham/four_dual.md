# Four Z-only donors and two donors seeing both A and Z

OpenAI Codex. Informal lemma in the setting of four_same.md,
now assuming both remaining tokens see both A and Z, and no
other live gateway. Write L,M for their sources, possibly equal.
Every token can go directly to Z. Each Z-only token has packed
alternatives to A and a gateway of b as before.

## Target stock

Four direct moves to Z force the binary T case. The holes
include r,a,c. To see that b is also a hole, choose packed
relays R,S from one Z-only source P to A and a gateway of b
respectively. L can supply a fifth horizontal input at S by
the route L,A,R,P,S. Shorten if L=R. If R already receives
a b offer use R as the fifth relay instead, via A, since it
then sees a b gateway and cannot be L. Thus we have five
inputs for b with the relay spares intact. Group as in
occupied_source.md to give two arrivals at b in D.

As in six_vacant.md, Z must be empty in T, and at most one
distinct donor site has a T spare. Any live donor over a T
spare requires A empty in T, since otherwise it transfers
vertically via A and the remaining live donor and four
horizontal offers supply a in D.

If a Z-only source P has a T spare, L and M sit over holes.
If A has a T spare then the packed A relay R of P must be
a T hole: otherwise P transfers vertically via R,A and three
horizontal and two direct offers remain. When R hosts a live
token, send P vertically and on to R and the live token
vertically at R. Together they reach a via A in T. Three
remaining horizontal offers give two A receipts and the
other live token a third, so again we solve.

Consequently all four Z-only donors must be concentrated at
one source X. Indeed with no Z-only source over a spare, two
different sources would consume both residual holes leaving
L and A over spares. With P over a spare and another Z-only
source over a hole, the last hole must host both live tokens,
forcing A occupied in T and R at that last hole. This is the
preceding solved case.

## Base experiment and a replacement rule

Use the following observation. Suppose an acyclic base solution
starts with three pairs at X and only singles or holes elsewhere.
It stops at the first pair on an exit. Suppose two X pairs and
all original spares are available, plus an extra pair at L with
a walk to X through available spares before its endpoint. Take
the first meeting of this walk with the solution ancestry,
including X. If the meeting is X, one extra unit there plus
its spare and the two pairs give three moves. Otherwise shorten
the walk to a simple prefix ending at the meeting site. Supply
one extra unit there, using the pair at L and spares outside
the ancestry. If L itself is the meeting site just retain the
extra pair. Delete one unit of edge flow on an ancestral path
from X to the meeting. At each intermediate site this loses one
receipt but saves an outgoing move costing two. The endpoint
has its missing input replaced, and X now needs at most two
moves. The acyclic remainder can therefore be executed. The
walk may use spares present in D even if absent in the base
test. This observation does not assume disjoint packed routes.

If X is empty in T let Y be the other residual T hole. Use the
base experiment of six_vacant.md with holes r,a,b,c,Z,Y and
three pairs added at X. For a first exit occupied in D use a
simple path with one X token, or start at its last Z with two
direct tokens if it passes Z. Four other tokens remain for Z.
For an empty exit use the clean path guaranteed by the one-loss
count in six_vacant.md. Spend two X tokens to copy it in T,
preserving every D spare by sending two units to the first
neighbor before transferring. Replay the base solution in D
using the replacement rule along L,A,R,X, shortening loops.
The resulting two arrivals transfer at the exit to meet the
T arrival.

## X occupied in T

Both live tokens must now be at holes. If A has a T spare,
the only case not already solved is a packed relay R at a
hole different from the two live sources. Then both live
tokens are at the other hole Y. If A is a T hole both live tokens again
share the other hole Y. Write H for the residual T hole other
than Y, so H is A or R.

This time the base holes are r,a,b,c,Z,H. In particular Y is
occupied in the base experiment. The occupied-exit argument
is unchanged. For an empty exit follow the clean base path in
T, starting with one X vertical move and its T spare. Its only
possible internal T hole is Y. Transfer one live pair vertically
at Y if necessary, supplying that missing spare. This leaves
every D spare intact, including the one at Y required in the
base test. The three remaining X pairs replay the full base
solution. Transfer the final pair at the exit. This proves
the lemma without a distinct-site assumption.

The replacement rule and graph argument are informal. The
finite balance tests in four_dual.py cover the local changes
to an acyclic plan and the target stock cases.
