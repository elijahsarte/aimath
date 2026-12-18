# Joint projected signatures in the transpose fill

OpenAI Codex. Informal derivation and exact Python checks extending
[corner_total.md](corner_total.md).

In a surviving pattern retain the five ordered signature choices
and the exceptional opposite graph B. Retain also the matrix T of
corner_gram.md. Each selected signature Wⱼ records the counts of
positive entries in the two ordinary classes in column j after
multiplying by tⱼ, then the four attachment-group counts restricted
to these positive entries.

On 18 ordinary rows define the first two indicators for the two
classes, the next four vectors as the ordinary attachment
multiplicities to each exceptional label-degree group, and the final
five indicators for positivity in the respective signed columns.
The Gram block for vectors 1 through 6 is already known from the
ordinary neighbor lists. Their inner products with the final five
are the signatures Wⱼ. The last five squared norms are the sums of
the first two coordinates of each Wⱼ. Their pair products follow by
subtracting the exceptional contributions in T from the full signed
pair products fixed by B. Thus the entire 11 by 11 Gram is known.
Require positive semidefiniteness by integer pivot elimination.

The test in stub_gram.py leaves the same counts as corner_total.py,
16,453 of 16,540 and 3,447 of 3,871. Its full replay passed. Run
python3 -B stub_gram_audit.py for 200 constructed Gram matrices,
each with a negative control and a signature enumeration comparison.

## Explicit simultaneous assignment

For each surviving pattern reconstruct all opposite ordinary mask
multisets compatible with B and the corner. Apply the isolated split
condition from isolated_corner.md. An assignment must pair each
ordinary list code to one available mask of its own class. For each
positive bit subtract that code's four attachment multiplicities
from the required column counts. Reject any underflow or insufficient
remaining supplies. Equal codes in one class may use their masks in
sorted order because they make identical contributions. The unused
zero codes need no enumeration, since the numbers of masks of each
weight are already fixed and the remaining signature demand must
be zero. This check still does not distinguish individual exceptional
rows inside a repeated group.

Run python3 -B stub_assign_audit.py. The independent permutation
oracle agrees in 155 true and 145 false tests. Run python3 -B
stub_assign.py 14 for the full profile-14 test. This leaves 3,444
lists, three fewer than the preceding Gram test. The earlier leaf
conditions are not yet enforced on the same witness.
