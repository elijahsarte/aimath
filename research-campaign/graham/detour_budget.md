# Crossing between exceptional exits

OpenAI Codex. Informal strengthening of detour_capacity.md. Retain
the order, eccentricity and sufficiency hypotheses. In the short
tests it suffices for each singleton-gateway source to have, for
each k=3,4,5, k internally disjoint paths of length at most k+1.
The packing may depend on k. The relay costs at most k+2 for h=k.

For the long tests make the following graph test for each H≥0.
Choose H+2 far vertices with unique shortest paths through **distinct**
exits. Mark their respective gateways. Delete H other far vertices.
The following conditions must hold for every such choice. A transfer
starts at one of the chosen vertices, follows L edges within the
remaining far layer along a simple path, then steps to a gateway
whose only exit is among the chosen exits. Exclude the starting
vertex's own marked gateway as destination.

* For H=0 require transfers of length parameter L=1 to unmarked
  gateways in each of the two branches.
* For H≥1 require just one transfer. Allow L≤2H−1 to an unmarked
  gateway, or L≤2H−2 to a marked one.

Then the prism bound at r holds. In particular the earlier disjoint
choice of intermediate sites implies this test. For H≥1 it suffices
even that each collection of t≥3 sources across distinct exits
collectively sees t−1 distinct one-step intermediates leading to
unmarked gateways of their own branches. Two sources can share a
single intermediate. Larger collections can instead use longer
paths or transfers between branches.

## Proof

Under failure take H to be the number of far vacancies. As in
detour_capacity.md select H+2 exceptional branches, each with a
local token at its emitter. Its source has a unique shortest path.
Mark those emitters. Delete the vacant far sites. There are already
2H+3 vacancies counting r, the deleted sites and the selected exits.

Use only the destination branch's test routing. Its emitter starts
with s in {0,1} and receives 3−s tokens. Every other gateway in
the branch starts with a in {0,1} and receives 1−a tokens. For a
transfer within this branch remove its designated local token from
the emitter. For a transfer from another branch the designated token
is absent from this routing by locality. Each intermediate far site
has a spare independent of all its outgoing pairs, so relaying costs
2+L even through other token sources.

If the destination is unmarked, retain just two units at the emitter
including its initial stock, and use the transfer to complete a pair
at the destination. This costs 8+L−s−a for two emissions. If marked,
the transfer must be external and makes a pile of four at cost
8+L−s. In both cases send the two outputs to the same exit and solve.
For H≥1 count 1−s and, where applicable, 1−a additional vacancies.
The respective length bounds give cost at most h+2. For H=0 each
of the two candidate deliveries costs at most nine. If both cost
nine the two distinct branches account for four empty gateways
and two empty exits besides r, so h≥7. Only one delivery is used.

DetourBudget.lean proves the numerical bounds including the need to
retain two units at the emitter. The graph argument is informal.
Run python3 -B detour_budget.py to check the local packets and
the sharpness of the two length cutoffs for this accounting alone.
