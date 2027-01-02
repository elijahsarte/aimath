# Four holes, two empty exits

OpenAI Codex. Informal argument completing the two-gateway case.
Keep the assumptions of four_one.md. The holes are r,e,f,z where
e,f are exits. Five pair tokens remain. Exclude prices at most six.
Each far token has a live (occupied) gateway. All live offers
lead to unclaimed empty exits. Two different tokens cannot offer
the same exit via different live gateways. Assign a fixed reachable
exit to each live gateway. A repeated z must also lead to an empty
exit since two tokens there solve for five via an occupied one.

At most one near token occurs. If present it claims f and all four
far tokens must use the same live a to e and vacant z, which must
lead to e (otherwise combine two via z with the claim). Set this
case aside. Otherwise choose two gateways per far token. If a
row uses two live gateways c,d assigned to the same exit f,
all four other rows must use the same a to e and z. Set this
case aside too. If neither occurs, use one live gateway per
represented exit, called a,b for e,f. All rows are ab,az,bz.
Whenever z leads to an empty exit fix one and label it e by
interchanging names throughout if necessary. When z leads only
to occupied exits it appears at most once, leaving four ab rows.

## Mixed assignments

The all-ab case and the case of four ab rows with one other
are covered by suffix_audit.md and transit_cut.md. These use
only the listed choices. The all-bz case with z leading to e
is the two-common-gateway case of twin_bypass.md with the
suffix repair. The all-az case with z leading to e is exactly
the final case of four_one.md, with its g,a,b here replaced
by a,z,f respectively. That proof does not require the last
hole to be a nonexit.

For other multisets apply the bypass with marks a,b,z,e,f.
last_four.py checks each of the three possible sole gateway
hits. Assign all five tokens to the indicated gateways, spend
one pair for the suffix at the hit gateway and still deliver
again via the two exits. For a clean bypass or a sole exit hit
we try choosing one token before learning the endpoint. After
its ordinary path to r or its prefix to an exit, assign the
other four to deliver twice in total. These checks leave only
multisets with at least three az rows. Call these regular.
For each regular token the root and f endpoints still succeed.
Thus it has a path to e with interior disjoint from the marks.

Three regular tokens via a give price seven, so T has six holes
including r,e. The script checks two additional facts. After
using one regular token the other four can send two to e even
without a's spare. After using two regular tokens the other
three can send two to e with that spare. Hence a and z must be
vacant in T (use one or two tokens respectively to transfer
at that gateway). Every ordinary regular predecessor of e is
also vacant by transferring there with its spare. At least one
of b,f is vacant, since one token to b and its spare permit
transfer there. Thus the last predecessor w is unique, and all
far sources have T spares by distance.

Choose two regular tokens and their ordinary paths to w. Transfer
one token at its source and follow its T path. Send the other
along its D path and transfer at w. Reach e in T. The remaining
three tokens send two to e in D, enough by transfer at e.

## One isolated token

There are four regular az tokens and one at y, either claiming f
or using two live gateways c,d to f. Now z may lead to e or f.
As in exceptional_f.md no regular path with interior avoiding
a,z,e,f can reach f, since one can combine with the claim or
truncate at the first of c,d and use the other gateway for y.
The remaining three regular tokens deliver via a. The same
exclusion prevents a regular path to e from passing through
y or its indicated gateways. A regular source cannot equal y.
An ordinary root path also solves, as does a suffix from a
using one regular token to start it.

A suffix from z uses two regular tokens. If z leads to f, use
the other two via z to f and combine with the isolated token.
When using c or d here the suffix must avoid at least one of
them. In fact if the suffix meets either, the isolated token
can itself start the suffix there, leaving all regular tokens
unused. If z leads only to e, an ordinary regular path to e
would combine with one remaining token via a (splice in case
of intersection). If no such path exists the bypass with
a,z,e,f and one transit site forces a suffix from z avoiding
that transit site. Thus two internally disjoint suffixes exist
by integral flow. Four regular tokens start them via z.

With all these suffixes excluded, two regular tokens have
disjoint-transit ordinary paths to e, by the same two-unit
flow as in four_one.md. Their predecessors w,w' are distinct
T holes by transfer there and three via a. Again T has six
holes including r,e. At least one further hole is required
at y,f or the indicated live gateways of y, since otherwise
the isolated token transfers at its source. This hole is distinct
from w,w',a,z and the regular sources.

A T-occupied regular source forces both a and z vacant by
transfer at the source. For e the three other regular tokens
deliver via a. For f use two via z and the isolated token.
This would require seven holes. Thus all regular sources coincide
at the sixth hole x and a has a T spare. Transfer two at x and
reach e via a in T. The two other regular tokens can use the
disjoint prefixes to e in D and transfer there. This concludes
the argument.

The counts and assignment checks are exact Python. The routing
is informal. See two_gateway_prism.md for scope and dependencies.
