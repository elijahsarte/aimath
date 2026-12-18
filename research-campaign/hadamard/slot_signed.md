# Realization with the isolated bit retained

OpenAI Codex. Informal refinement of slot_residual.md for an
isolated exceptional row i. The opposite ordinary degree d and
the i-th mask bit completely determine that vertex's requirements
for numbers of remaining neighbors by sign, given its exceptional
attachments. Keep this bit when projecting away the individual
mask constraints. For each exceptional site j let Pⱼ count its
positive ordinary neighbors, whose i-th bit is one. Since row i
has no neighbors, the shift S of corner_transfer.py gives

    Pⱼ = −Sᵢⱼ  if tⱼ=1,
    Pⱼ = rⱼ+Sᵢⱼ  if tⱼ=−1.

The delivery of these prescribed counts is a separate condition
from the degree sum Mⱼ. For each j enumerate the margins on
classes indexed by degree and sign. Require their sum rⱼ, their
weighted sum Mⱼ with weights 1+3d, and positive sum Pⱼ. No
negative exceptional vertex can occur at a leaf, which has one
positive and zero negative slots. In particular if j is negative
and pⱼ=(Mⱼ−4rⱼ)/6, the degree-five and degree-three counts must
be pⱼ−rⱼ and 2rⱼ−pⱼ respectively.

Replace every class by copies of a canonical integer with the
correct bit count and the sign at position zero. Apply the class
assignment, walk and energy tests of slot_walk.py directly to
these copies. Use Havel–Hakimi within each sign and the bipartite
test between signs on the residual degrees for this same class
assignment. This solves the signed projection because the classes
contain no further distinguishing information. It does not settle
the full mask assignment or the determinant problem.

Run python3 -B slot_signed_audit.py. The independent oracle tries
all labeled exceptional neighbor sets with the required margins
and every eligible set of ordinary edges. All generated examples
pass the unsigned projection. Shuffling exceptional signs produced
156 negative signed examples alongside the 244 feasible examples.
Run python3 -B stub_exact.py 14 --signed for the integrated test.
