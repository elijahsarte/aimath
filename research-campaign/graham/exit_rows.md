# Prisms beyond split graphs

OpenAI Codex. Informal extension of split_prism.md. Suppose G has
diameter at most three and for every pair at distance three their
open neighborhoods are completely joined. Then π(G □ K₂) ≤ 2π(G).
For instance this includes independent blow-ups of a four-vertex
path, with an induced four-cycle when the middle parts both have
size at least two. No clique assumption on either middle part is used.

Here is a more general local test. Let p=n+g suffice. At an empty
root r select d≥1 neighbors as exits, with d≥2 if g=0. For each
site x outside the closed neighborhood of r require either

* adjacency to some exit, or
* a set of at least max(1,2−g,6−g−d) neighbors outside the closed
  neighborhood of r, each adjacent to every exit.

For the stated graph theorem choose all neighbors as exits. Sites
at distance two use the first option. At distance three take the
entire neighborhood of x by degree_bound in SplitPotential.lean and
the minimum degree observation of split_prism.md. Orders ≤2 follow
from radius_two_prism.

Use the same prism test as in split_prism.md with h holes and L=h+g.
Assume no pair is already at a root neighbor. Call a pair near if
it can send directly to an exit, and otherwise far. For each near
pair choose an exit. An occupied choice solves for three. Two pairs
choosing the same exit solve for four, sufficient if L≥2. For L=1
all exits are occupied. We may therefore assume that near pairs use
distinct empty exits. If b exits are empty, at least L+1−b far pairs
remain. A far row is the set in the second option above. There are
at most h−1−b vacant nonexit sites besides the root, strictly fewer
than the far pairs. Thus a packet exists among the far pairs by
ExitRows.pack. Here H is the set of those vacant sites. As before,
one packet can send one pebble to any chosen exit.

At L=1 the two far pairs use distinct entries and exits. At L=2
an exit is occupied and a far row has a spare, giving cost four.
For L≥3 an occupied exit costs at most five using a packet.
If all exits are empty, L≥3 and every far row has at least 7−L
spares. A near pair and a far packet solve for five at L=3 and at
most six otherwise. With only far pairs use four distinct spares
at L=3, two at L=4,5 and double_pack at L≥6 since
L+1 > (h−1−d)+2. The two packets cost at most eight and their
disjoint resources allow both to send to the same exit.

ExitRows.lean verifies both packing statements, including disjoint
pair and spare sets. The graph reduction and applications remain
informal. exit_rows.py checks 1,130,354 scalar cases through L=32
and d=33. It tests counts only.
