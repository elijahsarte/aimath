# Two exits with two gateways apiece

OpenAI Codex. Informal theorem. At p=n and eccentricity at most
three, the prism bound holds if every far site has either

* three internally disjoint shortest paths, or
* four distinct adjacent gateways, two leading to one exit and two
  leading to a different exit.

The choice may vary by source. In the second case a gateway need
only reach its assigned exit. Extra edges can still be used.

Use three_paths.md, including its notation and the adaptive bound
for h≥6. Call the two types A and B. At h=1 two far pairs can route
on disjoint interiors. When one has type B, choose that path last,
avoiding one exit and one gateway. At h=2 some path has occupied
interior. For h=3,4,5 use the same F=h+1−j far pairs and b empty
exits, H=h−1−b. Again assume no solution of cost ≤h+2. If b<2
each far pair needs at least min(3−b,2(2−b)) empty gateways leading
to occupied exits. These are distinct even across pairs since two
pairs sharing one solve for five. Their number exceeds H.

Call an exit live for a pair if accessible through an occupied gateway.
All live exits are unclaimed empty exits.

**Three holes.** Here b=2 and H=0. All four pairs are far and of
type B, with the same two exits. Each row has four distinct gateways.
We can choose distinct representatives so the two exits receive even
numbers of pebbles. If a gateway can send to either exit, choose it
on a row offering it and complete greedily. Its final choice fixes
parity. Otherwise color gateways by their unique exit. A matching
of the four rows to distinct gateways exists with at least two red
by matching the first two to red and completing greedily. Likewise
one exists with at least two blue. In their symmetric difference
alternate components are cycles or paths with both ends on the
gateway side, since each row is matched twice. Switching one component
changes the red count by at most one. Thus some matching has exactly
two red. Both cases give two deliveries.

**Four holes.** At b=2 all rows have both exits live and a type B
row has two occupied choices at one exit. This permits a distinct
gateway from any other row at that exit, solving for six. At b=3
all rows have at least two live exits and H=0. Again a type B row
shares an exit with another row, and has two choices there. Thus
only type A rows remain. This is exactly the four-hole argument
of three_paths.md, including the target-layer exception.

**Five holes.** Each pair has at least min(3−H,ceil((4−H)/2))
live exits. For b=2,3,4 this gives respectively at least 1,2,2.
Multiplied by F=6−j these exceed 2(b−j), so one exit has three
distinct pair offers. Two distinct occupied gateways suffice for
six, or three pairs using one occupied gateway cost seven.

mixed_paths.py checks 31 scalar cases and all globally colored
four-row multisets with four to eight gateways up to swapping
colors. The respective counts are 1,15,621,6700,126231. The
matching and graph implications are informal.
