# At most one empty exit at four holes

OpenAI Codex. Informal argument under the hypotheses of
five_isolated.md. In the opposite-layer odd test D there are
five tokens and h=4 holes. Exclude a delivery costing six
or less, or any two deliveries. If there is no single-gateway
far token, apply two_gateway_prism.md.

No token lies at an exit. If no exit is empty, all five
tokens must be far with vacant gateways, each usable at most
once by the price-five test. Only three vacancies besides r
are available. Therefore let a be the sole empty exit.

Take three packed paths from any single-gateway donor,
truncated at first exits. They hit all three nonroot holes
once apiece since an unblocked path costs at most five.
Two must end at occupied exits b,c. Their holes are either
far sites or vacant gateways to occupied exits, since the
direct path and the two horizontal alternatives descend
immediately once they reach a gateway. In particular there
is no vacant gateway to a.

## Five live singleton donors

A live token is a far token seeing an occupied gateway. At
most two tokens can see vacant gateways. Every other token
is live or a near claim at a. A near claim is impossible
since another such token or a live token combines with it
for at most five. The three or more tokens seeing no vacant
gateway must all see the same occupied gateway A and no
other. Two different offers to a deliver for six. These
tokens are singletons.

If either of the two non-exit holes is far, send two
singletons to that site, since their packed alternatives
each use it. The suffix of either route gives a delivery
for six using the gateway and exit spares. Thus both holes
are gateways Y,Z leading to b,c respectively. Any direct
offer to Y or Z now combines with a packed offer from one
of the singletons for six. Therefore all five are singletons
direct to A and have packed alternatives to Y and Z.

The five Y offers have one common far relay W. Otherwise
two distinct relays deliver two to Y with its exit spare
at b, and three direct tokens via A with its D spare give
a second delivery through a. Likewise Z has a common relay
S different from W by disjoint packing.

## Target-layer contradiction

The three-direct price seven at A forces binary T with six
holes by three_paths.md. The root and a are empty in T,
since a pair at a in D transfers vertically. A is empty
as well, since five direct inputs and the D spare give
three vertical transfers and a T spare would make four.
Both b and c are T holes since three tokens through W or
S give two units at the corresponding vacant gateway,
yielding a pair at the occupied exit in D.

At least one of W and Y is empty in T. Otherwise use one
token to reach W in D and transfer there with its D spare.
The T spares at W,Y move an arrival to b. Send the four
remaining tokens through W in D. Even without its spare,
W sends twice to Y, giving a D pair at b. Transfer it
for the second arrival at b in T. The same argument at
S,Z forces a second hole. Thus r,a,b,c,A and one of each
of the disjoint pairs W,Y and S,Z require seven T holes,
impossible. Original pair injections are always separate
from the transit spares.

Exact four_low.py checks the capacities and the local
vertical budgets. The graph result remains informal.
