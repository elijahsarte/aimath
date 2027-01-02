# A small two-sided incidence representation for profiles 9 and 14

OpenAI Codex. Informal necessary conditions and exact Python checks
under even30.md. These use binary Grams on both axes and the
normalization and moment identities of joint_four.md. For each
remaining profile at 30 edges both axes have precisely five
exceptional labels, three zero and two equal to two. All the other
labels are one. This holds on the opposite side after check_even.py
and is checked again during the corner enumeration.

Let s=u−1 and t=v−1, supported on exceptional rows and columns.
Use A,B for the two graphs and d,b for their degrees. As Zv=d+u
and Z1=4u−1, we have Zt=d−3s−2. Transposition gives the other
equation. On the five by five corner form the signs sᵢZᵢⱼtⱼ.
Their row sums are sᵢ(dᵢ−3sᵢ−2), and analogously for the columns.
Enumerate all such corners, sorting their columns lexicographically
with positive signs first within identical (t,b) classes. This
ordering loses nothing because the column graph is not yet fixed.

Record Xᵢⱼ=sᵢZᵢⱼ on all five exceptional rows. Every ordinary column
j has exactly (bⱼ+3)/2 positive signs there. These sizes are in
{2,3,4,5}. The positive count for row i is (23+4+3sᵢ)/2, and the
number of columns positive in both rows i,k is

    (23 + 4 + 3sᵢ + 4 + 3sₖ + sᵢsₖ(4Aᵢₖ−1))/4.

The 18 ordinary columns therefore have prescribed positive counts
Pᵢ and joint counts Hᵢₖ after subtracting the corner. Enumerate all
induced graphs A on the five rows matching the saved neighbor-type
lists there, without using other adjacencies at this stage.

## Exact factorization

Write nⱼ for the number of masks of size j among those 18 columns.
Enumerate the missing elements of the size-four masks, with fᵢ
occurrences of i. All size-five masks are fixed. If pᵢ counts
size-two masks containing i, then

    pᵢ = 2Pᵢ − Σₖ≠ᵢ Hᵢₖ + n₄ − fᵢ + 2n₅.

Indeed each mask through i contributes three minus its size in
the difference. For each pair i,k, the total number of copies
of that pair as a size-two mask or as the complement of a
size-three mask equals

    Hᵢₖ − Pᵢ − Pₖ + n₃ + n₄ + n₅ + pᵢ + pₖ.

This follows by inclusion-exclusion on the masks of size at least
three. Split these ten multiplicities between pairs and complements
using the prescribed incidences p. Each split determines all 18
masks up to permutation and the script checks every resulting
incidence. Permuting ordinary columns within equal degree is free
at this stage.

## Coupling the axes

Keep the exact weighted sums on exceptional rows

    Σⱼ bⱼ Zᵢⱼ = 1 + 23sᵢ + 3dᵢ + 4(As)ᵢ.

This is the first moment in joint_four.md with label sum 22.
The right side depends only on the exceptional induced graph and
prescribed degrees. Repeat the factorization on the transpose,
keeping the same corner, now allowing every possible induced B
of degrees bounded by b. Keep the transposed weighted sums too.

Run python3 -B corner_count.py and python3 -B paired_corner.py.
A test here consists of a row profile, an opposite degree-label
profile and an induced A graph as above. Tests are shared between
multiple saved neighbor lists. Counts include possible symmetries.

| Row profile | Tests | One-sided fills | Tests surviving both moments and fills | Paired fills |
| --- | ---: | ---: | ---: | ---: |
| 9 | 112 | 5,426 | 86 | 1,119,122 |
| 14 | 33 | 602 | 30 | 80,922 |

The one-sided test left all 145 types. The simultaneous test
eliminates 29 types but still leaves at least one option for each
of the 16,540 and 3,871 lists passing the prior dual check.
Neither count verifies that the remaining 18 by 18 sign block
exists. A next test is to impose AZ−ZB on the fixed corner.
