# Counting unavoidable repeated wedges by subsets of middle types

OpenAI Codex. In the setting of triangle_project.md and
triangle_lists.md fix two endpoint types i,j, allowing i=j.
For each type c of a middle vertex the list gives w_c wedges
with these endpoint types by pairing stubs there.

Let V_ci be the type i vertices whose lists contain type c.
Let H_c be all unordered pairs of distinct vertices from V_ci
and V_cj, one from each. In particular these sets can be much
smaller than the set of all pairs of the two types. For a set
C of middle types write

    w(C) = Σ_{c in C} w_c,    H(C) = union of H_c over C.

For each endpoint pair u let q_u count its common neighbors.
For any integer l≥1,

    Σ_u max(q_u−l,0) ≥ max_C ( w(C) − l |H(C)| ).

Indeed all the wedges with middle type in C use endpoint pairs
in H(C), and only l of them at each pair can avoid contributing
to the sum. The empty set gives a bound of zero. Use different
maximizing subsets for each l and add. At maximum degree four
only l=1,2,3 can contribute. The resulting sum on the left is
Σ_u binom(q_u,2). Add the lower bounds over all unordered type
pairs and divide by two, rounding up, to bound the four-cycle
count. Each cycle is counted once per opposite pair. Taking
all middle types already gives the earlier lower bound, since
the set union is contained in all pairs of the specified types.

Run python3 -B triangle_wedge_set.py. The script encodes a pair
by the position of its endpoints in a 23 by 23 table. For
unequal types the smaller type comes first and for equal types
the smaller vertex comes first. This fixed encoding is needed
for the unions. Every subset of types with positive wedge
count is checked. Adding a zero-count type never improves a
bound. The script also checks that the new lower bound is at
least the old one for every retained list.

With this replacement, the exact triangle_project.md comparison
at the record threshold gives the following counts of retained
records requiring at least six triangles.

| Profile | Records | Sorted | Add distinct | Add projection instead | Both |
|---|---:|---:|---:|---:|---:|
| 9 | 16540 | 1658 | 1741 | 1825 | 1911 |
| 14 | 3871 | 3804 | 3805 | 3805 | 3806 |

The improvement is concentrated on profile 9. These are exact
Python arithmetic tests with an informal argument, conditional
on the earlier retained list and sign realization hypotheses.
No formal graph proof is claimed.
