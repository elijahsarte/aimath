# A claimed third exit

OpenAI Codex. Informal continuation of last_gateway.md. In the
four-hole case with three empty exits e,f,g, suppose one pair is
at a neighbor y of e. It cannot reach f or g or an occupied exit
if a far source can also use that exit cheaply. More precisely all
four remaining pairs must be far, since with two claims a far pair
has no two available exits. Each reaches both f,g and no others,
since combining a live offer with the near claim costs five.
Two different gateways at either exit on distinct rows solve for
six. Hence all four use the same two distinct gateways a,b to f,g
respectively. These differ from y, which can reach e. Three pairs
and the spare at a give a packet costing seven, forcing B=D and T
binary with six holes. They include r,f,g, since three pairs can
send two to either B exit and hence one vertically. At least one
of y,e is empty in T, since the near pair can transfer at y.

From any far source x choose a path avoiding a,b to the first of
e,f,g, using the bypass fact with those five sites and separation
from r. The path cannot reach or pass through y or end at e.
Otherwise use one far pair along the prefix to e (via y if needed)
and combine with the near pair sent to e. Passing through y uses
only its spare. Three other pairs solve via a. Say the path ends
at f, with last predecessor z. It differs from x since x is far,
and is neither a,b nor y. If z has a T spare, relay one B pair
to z and transfer vertically with its B spare. This sends one to
f in T. Three B pairs through a send a second vertically. Therefore
z is empty in T.

Only one more T hole is possible. If any far source has a T spare,
that pair transferred at its source can send one to either a or b
in T. With a spare at the chosen gateway this sends one to its exit,
while the other three pairs put a second there by vertical transfer.
Thus both gateways would be empty, impossible. Consequently all
four pairs begin at the same x, the last T hole, and a,b have spares
in T. The bypass interior up to z is occupied in T except at z.
Transfer two pairs at x and follow the prefix in T to place one at z.
Use a third pair along the same prefix in B and transfer at z to
place a second there. Send one to f in T. The fourth B pair and
the B spare at a transfer one to a in T. Its spare gives the second
arrival at f. Thus the claimed-exit case always solves.

near_exit.py checks the finite hole and resource arithmetic. The
geometric path argument is informal.
