# Matching every exceptional neighbor individually

OpenAI Codex. Informal argument and exact Python checks extending
[stub_joint.md](stub_joint.md). In each supported reduced table
enumerate the five columns of p, choosing the smallest domain
first. The already fixed shift gives each q column, which intersects
the five leaf-refined row domains. Continue only if no row is empty.
For each resulting q let Dᵢⱼ equal qᵢⱼ when sᵢ=1 and aᵢ−qᵢⱼ
otherwise. This gives required positive-mask counts at each of the
five individual exceptional vertices, resolving both repeated
label-degree groups.

Each ordinary row with nonzero attachment code now chooses both
one available mask of its degree and one subset of the five
individual exceptional rows. Within each group that subset must
have exactly the multiplicity prescribed by the code. Assign it
only if enough leaf or nonleaf slots remain at each selected
exceptional row. Subtract the mask's five bits from the corresponding
rows of D. The remaining coordinates must lie between zero and the
remaining attachment count. Unattached ordinary rows cannot affect
D or the slot totals. As in stub_assign.py, sort the assigned masks
within equal codes and degrees. Any valid solution can be sorted
this way by permuting the mask and chosen subset together.

Run python3 -B stub_exact_audit.py for 120 positive and 120 negative
Cartesian comparisons. The replay python3 -B stub_exact.py 14
retains 3,441 of 3,871 lists, three fewer than the common-fill
screen. In particular the same ordered masks and the same individual
neighbors now realize every tested q entry. Ordinary-ordinary edges,
a simultaneous realization of p on the opposite side and the central
18 by 18 sign rectangle are still unverified.
