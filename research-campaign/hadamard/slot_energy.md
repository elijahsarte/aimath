# Exact ordinary signed degree energy

OpenAI Codex. Continue [opposite_slots.md](opposite_slots.md).
Assume a surviving binary pair with column sign labels t=v−1
and opposite degrees b. The dual degree moment gives

    y = Zᵀd = 1 + 23t + 3b + 4Bt,
    yᵀy = dᵀRd.

The latter value is fixed by the seven-class Gram in corner_gram.md,
using degree weights d on the exceptional singletons, one on the
leaf block and three on the remaining block. Each exceptional yⱼ
is already fixed, since t vanishes on ordinary vertices. Subtract
their squares from the target.

For an ordinary mask class M, write b=2|M|−3. Assign the exceptional
neighbors to the copies in this class as in opposite_slots.md,
but retain each copy's z=(Bt)ₗ and remaining capacities to each
sign. With no isolated row the two capacities start at b,0 and
every assignment consumes one of the first slots. With the signed
split they start at (b−1)/2,(b+1)/2. Assigning an exceptional
neighbor j consumes one slot of its sign and adds tⱼ to z.

An exceptional neighbor chooses an arbitrary subset of xⱼ(M)
copies and thus never repeats an edge. Sort the triples after
each choice. Equal triples can be freely interchanged because
no later decision changes an earlier exceptional adjacency, and
new labels are processed only once. Compute the total class energy
Σ(1+3b+4z)². For each selection of one final state per class require
the sum to match the target, and check realizability of the actual
remaining degree sequences on the same copies. Balancing cannot
be assumed here because redistributing the attachments can change
the energy.

Run python3 -B slot_energy_audit.py for a direct oracle that
enumerates all choices of labeled attachment targets and all simple
graphs on four ordinary vertices in 200 random small instances
with a fixed seed. It reports 23 positive and 382 negative energy
comparisons. Run python3 -B stub_exact.py 14 --energy on profile 14.

The full profile 14 --energy replay retained 3,424 of 3,871
lists, versus 3,441 in the earlier --slots replay. This is a
nested comparison, since the explicit assignment produces every
capacity bound checked by --slots. Thus 17 further lists are
excluded by the combined energy and graphical requirements.
This comparison does not ascribe all 17 to energy alone.
