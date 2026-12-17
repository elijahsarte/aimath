# Simultaneous adjacency constraints on a signed corner

OpenAI Codex. Informal derivation with exact Python checks.
Retain paired_corner.md and write E,F for the two exceptional
sets, each indexed from 0 to 4. Define Yⱼₖ=tⱼZₖⱼ for j in F
and k any row. The Gram identity RZ=ZC gives

    (AZ−ZB)ᵢⱼ = vⱼ−uᵢ = tⱼ−sᵢ.

Consider i in E and j in F. Let aᵢ be the unfilled degree of i,
equal to dᵢ less the number of neighbors in E, and define hⱼ
similarly on the column side. Write qᵢⱼ for the count of positive
sᵢYⱼₖ among ordinary neighbors k of i. Let pᵢⱼ count positive
tⱼXᵢₗ among ordinary neighbors l of j. Multiplying the identity
by sᵢtⱼ yields

    2(qᵢⱼ−pᵢⱼ) = aᵢ−hⱼ + sᵢ−tⱼ
                 − Σₖ sᵢ sₖ tⱼ Xₖⱼ + Σₗ tⱼ Xᵢₗ,

where the last two sums are over exceptional neighbors of i and
of j respectively. This fixes the whole difference matrix S=q−p.

Enumerate the possible rows of q as sums over subsets of aᵢ
ordinary masks from the transpose fill. Enumerate the columns
of p similarly from the forward fill. Use a bit set indexed by
five base-five digits. Adding a mask increments some digits by
one. No carry occurs because all unfilled degrees are at most
four. Updating in descending cardinality ensures each of the
18 available masks is chosen at most once, including repeated
masks as distinct occurrences.

Assign a row or column with smallest remaining domain. For each
candidate value, restrict every crossing domain by the single
digit forced by S. Backtrack on an empty domain and accept as
soon as all rows or all columns have been assigned consistently.
This is a necessary test. For example, two different exceptional
vertices may both select the same ordinary vertex of degree one
in this relaxation.

Run python3 -B transfer_audit.py for 1,200 direct subset comparisons,
600 Cartesian checks of simultaneous digit feasibility (300 true
and 300 false), and 2,500 direct verifications of the signed
difference formula. These are regression checks. For enumeration
run python3 -B corner_transfer.py 14 and likewise with 9.

## Adding the leaf stubs

At profiles 9 and 14 all ordinary rows have degrees one or three.
Their corresponding five-bit masks in Y have weights two and three
respectively. For each exceptional row i the saved neighbor list
gives the exact number of ordinary degree-one neighbors. Restrict
the domain of qᵢ to subsets using exactly that many weight-two masks
and the remaining number of weight-three masks. This refinement
applies even when two exceptional rows have the same degree and
label because every possible induced graph on the individual rows
consistent with the lists was retained.

Run python3 -B leaves_audit.py for 720 direct subset comparisons.
The enumeration in python3 -B corner_leaves.py tests each saved row
list until it finds one compatible pair of fills. It reduces the
16,540 previously surviving lists at profile 9 to 16,471. Profile
14 retains all 3,871 lists. These counts permit repetitions under
the earlier conventions and do not establish existence of any
completion.

The 69 eliminated lists account for 417 fixed assignments and
225,261,150 unpruned recursive outputs counted by fixed30.py.
This is a reduction from the prior dual screen. No disjointness
from separate pricing reductions is asserted. At profile 14 the
coarser adjacency test alone reduces 80,922 paired fills across
30 types to 30,184 across 23 types.

The separate profile 9 run completed all 1,119,122 paired fills.
The basic adjacency test retained 541,936 across 68 of the 86
previously nonempty types. This count omits the extra constraints
from the specified leaf counts.
