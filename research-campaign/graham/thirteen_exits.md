# Degree at most thirteen at the root

OpenAI Codex. Informal prism theorem. Let n suffice on the graph
of order n. Let r have eccentricity at most three and at most
thirteen neighbors. Suppose every vertex at distance three with
only one neighbor at distance two has five internally disjoint
paths to r of length at most four. Then 2n suffices in the prism
at either target above r.

## Slack at frozen gateways

Use relay_matching.md up to the unmatched representatives. If
the anchor argument cannot finish, there are two nonflexible
unmatched representatives x,z whose full lists are disjoint.
They have different exceptional exits. Write k for the degree
of r. By exit_threshold.md select four distinct ordinary exits
from each of their five-path packings. Each of the eight paths
starts horizontally through an occupied far neighbor. Their
gateways are distinct, even across packings, since the full
exit lists are disjoint. As in distant_pair.md we have h≥11.
Thus even four gateway receipts costing three each are affordable.

Write E,H,D,Z as in relay_matching.md. Let S count frozen
multi-exit emitters with stock two after receipts. Such an
emitter contributes at most two in gateway ceiling plus receipts,
so it saves at least one relative to the allowance three used
in detour_capacity.md. This saving is separate from that at
each of the Z empty multi-exit gateways. Therefore

    E+8≤k,     D+2Z+2S+2H+4≤2E.

## Eight first transfers

Among the eight chosen paths consider one to an ordinary exit
f with doubled deficit d≤1. Its branch satisfies R+b≥m+1.
Here b indicates a frozen block. A transfer via a multi-exit
gateway solves immediately except possibly at one of the S
emitters. Indeed stock three reaches four. Stock one yields
an output to combine with the prior block, exit spare or branch
emission (one must exist by R+b≥m+1). A vacant gateway on the
list of an unmatched representative has a matched reserve and
the transfer completes the same output. The reserve and the
representative have distinct intermediate spares. Both are
local at exceptional branches, outside the test at f.

So apart from at most S paths, the transfer lands at a single-exit
gateway. As in ten_branches.md failure after the transfer implies

    R+1+2b≤m+2,    2R+d+2b=2m+2+J,

hence b=0, R=m+1 and J=d. The augmented stock pattern is one
emitter at three, every other gateway at one and the exit empty.
Call these exits tight. Any second external transfer to a tight
exit via a single-exit gateway solves. Via a multi-exit gateway
it also solves if the gateway has a unit, since b=0 excludes a
frozen emission and the ordinary emitter is separate.

Since D+S<8, at least one tight exit f has d=0. Its augmented
emitter has at least one original incoming token, local since
J=0. As in ten_branches.md the source w has a unique shortest
route via this emitter, since redirecting that token to another
available gateway would solve. In particular w is external to
every other ordinary or exceptional test.

## The second transfer

Choose four internally disjoint detours from w avoiding its
unique gateway. Each starts with a far neighbor. Of these four:

* At most H use a vacant far neighbor.
* At most Z use a multi-exit gateway still empty after freezing.
* At most k−E−8 use an ordinary exit outside the chosen eight.
* Among the eight at most S+floor(D/2) exits are not tight,
  since each deficit at least two consumes two units of D.

Their sum is at most k−10≤3 by the slack inequality. A remaining
path into an exceptional exit combines with its emitter, or
augments that emitter to four. Otherwise it reaches a tight
exit. Use its first transfer and the new one together. If it
is f itself, the second transfer diverts the original token at
w, leaving two units at the emitter. Its destination differs
from the emitter by choice of path, so still produces the other
output. If the two transfers need the same far spare, w and the
first representative share an occupied far neighbor, and w can
instead send through that neighbor and the representative's
spare to the latter's exceptional emitter. This costs at most
ten. Adjacent sources admit the shorter version. These are all
contradictions.

ThirteenExits.lean checks the deficit implications and both
pigeonhole estimates. thirteen_exits.py checks 660 budgets
including a conservative variant charging a vacant gateway at
just one stage. At degree fourteen the bound can reach four.
The full graph proof is informal and depends on the previous
small-hole arguments.
