# Six tokens at a common pair of vacant gateways with one exit

OpenAI Codex. Informal lemma for h=5 with holes r,a,b,e,f. All
six far tokens can use both a,b to reach e. The gateways are vacant,
and e,f are exits. Even if neither gateway leads to f, the prism
test succeeds. Four tokens via a deliver once for eight, forcing
the opposite layer to equal D and T binary with seven holes. In
particular r,e are vacant in T.

## Disjoint prefixes and a forced target vacancy count

Call a path ordinary if its interior avoids all five holes. No
ordinary token path can reach r or four remaining tokens via a
deliver again. No ordinary suffix from a or b to r is possible
either, since two tokens can start it, leaving four. Two tokens
have disjoint-transit ordinary paths to e,f, one to each. Indeed
apply the two-bypass argument in twin_bypass.md with the repairs
in suffix_audit.md. If both arrive at one exit we are done.
Take the paths simple. Their interiors are disjoint except that
one path could traverse the other's source, or their starts agree.

Both a,b are vacant in T. Otherwise four tokens can send two
vertically there from D. To add a third, transfer at a T-occupied
source or twice at a repeated source, then send to the gateway.
One of these options exists since only five holes remain besides
r,e. The gateway spare then makes four, enough to solve in T.

Write P,Q for the paths ending at e,f respectively. Every last
predecessor on an ordinary token path to e must be vacant in T.
Indeed it differs from the source by distance. If occupied in T,
use one token in D up to this predecessor and transfer there with
its D spare. Reach e in T. Four other tokens via a give the second
T arrival at e by transfer. Write w for the last predecessor on P.

## A base test forcing the other exit

Reserve any one or two tokens for use in T. Among the others no
two can reach e with disjoint transit by ordinary paths. Apply
the same flow model just to ordinary paths to e (stop at e and
delete a,b,f,r). With maximum flow at most one, either some transit
site t blocks all these paths or all except at most one token
have no path. In the second case omit that token and choose an
arbitrary ordinary site t. Thus three nonreserved tokens remain
available with no ordinary path to e avoiding t in transit.

Put one spare everywhere except r,a,b,e,f,t and add the three
pairs at their given sources, including at t if needed. The mass
is n. The ancestry argument of transit_cut.md supplies a simple
source-to-root path with at most one merger, hence at most one
internal hole. It cannot have a or b alone by the excluded suffix,
nor t alone by the excluded ordinary delivery. It cannot have e
alone by construction. It therefore passes f, and the solution
can stop when two reach f. These moves use only D spares and
the selected tokens. This proves f is vacant in T. Moreover a
T path to f from the reserved tokens would now solve immediately.

## Two residual vacancies

The T holes are r,a,b,e,f,w and one more site u. The interior of
Q avoids w by disjointness, and its source differs from w by
distance. It must therefore contain u before f, or transfer its
token at its source and use the preceding base test. If two tokens
start at u, transfer both there and follow the Q suffix instead.
Consequently at most one token starts at u. Also u cannot be
adjacent to e, since the Q prefix could then be redirected to e
and combined with P, leaving four tokens through a.

Apply the six-hole base test again, now with t=u and any three
tokens not starting at u. The short branch must pass e or f
without meeting u. A path to f could still meet w. But w is
adjacent to e, so consider the prefix to w in that event. On
a path to e the predecessor must be w by the vacancy argument
and the exclusion of u. Hence either a T path to f is available
by transfer at the source (then use the preceding forced-f test
with this token reserved), or we have an ordinary prefix to w
avoiding u. This holds for every triple of tokens not starting
at u. In particular choose such a triple excluding the P token.

Transfer the resulting token at its source and use that prefix
in T to put one at w. Use the P token in D to reach w and transfer
with its spare, giving the second. Reach e in T and transfer once
more at e using the four remaining tokens via a. This completes
the argument even if the two paths share interior vertices,
since they run in different layers.

single_terminal.py checks the finite cut and reservation choices.
The flow model, path extraction and prism conclusion are informal.
