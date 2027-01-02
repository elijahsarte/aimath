# Three holes with one empty exit and two live gateways per far token

OpenAI Codex. Informal prism lemma in the setting of two_holes.md.
Let the three holes in D be r, a neighbor z of r, and a nonneighbor
w. Assume each far token has at least two occupied shortest-path
gateways. Then the target is solvable. No second exit is assumed.

A token at distance one solves cheaply. A token at distance two
needs a vacant exit, and two such tokens suffice through z. Each
far route via an occupied gateway must lead to z, or four pebbles
suffice. A near token and such a far token solve for five, leaving n.
Thus assume all four tokens far. Any two can send two to z in B
using distinct gateways, costing six. Reverse compression therefore
forces B=D and T binary with five holes including r,z.

Every occupied gateway offered by any token is vacant in T. Indeed
if not, send that token to the gateway in B and transfer there with
the B spare, then send one to z in T. Two other tokens could send
two to z in B via distinct gateways different from the spent one
unless their residual choices after deleting it are identical
singletons. If all three remaining rows collapse in this way,
send all three through their common other gateway instead, giving
four with its B spare. Either way transfer at z. Consequently there
are just two or three offered gateways overall.

## Three gateways

All sources have T spares. Choose a token whose removal leaves all
three gateways represented. Each gateway occurring just once can
forbid only its own token, so such a choice exists. Apply the
five-site bypass to its source with Z the four nonroot T holes
and w. Transfer at the source and take the T path. A sole gateway
hole receives its second arrival from another token via the B spare
there. At z two other tokens via distinct gateways suffice. There
are no further T holes, even if w is used.

## Two gateways a,b

Every row uses both. Let u be the fifth T hole. If u differs from
w, choose a token with T spare if possible. Apply the bypass with
Z={a,b,z,u,w}, omitting the starting site. In the absence of a T
spare at any source, all four tokens start at u and two transfers
there start the path instead of one. A gateway or z is handled as
before with the remaining tokens. If u is internal, the source x
was occupied in T. Another token through a and its B spare sends
one to x, using its spare to start along the same B prefix. This
prefix avoids w and a, so it reaches u and transfers there with
its B spare, restarting the T path.

Suppose u=w. All sources have T spares. A bypass using only a,b
or z as its single hole, or avoiding all holes, solves as before.
Otherwise select two tokens. For either of them, even after forbidding
one further ordinary transit site v, there is a path avoiding a,b,z
to w and thence to r. Apply the bypass with Z={a,b,z,w,v}, omitting
the source if necessary. A path using only v as its exceptional site
would already solve. Fix one such suffix from w to r.

Send two tokens in B to w along internally disjoint prefixes avoiding
a,b,z,r. The unit transit network of twin_bypass.md has no cut of
capacity one by the preceding single-site avoidance, with injection
after the transit constraint. If a prefix meets the fixed suffix
strictly after w, use just that token to follow the suffix from its
first intersection. Otherwise two arrivals at w start the suffix.
In both cases two unused tokens through a,b solve again in B.

one_exit.py checks the row allocations and source choice. The
graph and flow arguments remain informal.
