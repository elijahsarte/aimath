# Projecting the residual out of the type space

OpenAI Codex. Keep the hypotheses, notation, Hermite comparison
and determinant threshold of triangle_rank.md. Two independent
improvements use only the same data in each neighbor list.

## Subtract a known positive term

With H=UᵀDU and g=UᵀDe take y=e−UH⁻¹g. Although D is
unknown, g is known since DU only uses neighbor type counts.
Type orthogonality of e gives eᵀy=B. Hence for B>0,

    eᵀD⁻¹e ≥ B²/(yᵀDy)
            = B²/(24B+4eᵀAe−gᵀH⁻¹g).

Equivalently we can optimize the residual direction by adding
any vector in the type space before applying Cauchy. Since y
has squared Euclidean norm at least B and D≥8I, the denominator
is at least 8B. Every column of the inverse used here is
checked by multiplication with H.

## Price distinct neighbors

For each ordered pair of types i,j define the gap as the sum of
squared differences (eᵥ−e_w)² over edges directed between them.
The sum of eᵥ²+e_w² is known from the incident stubs. Subtracting
the gap from it gives twice the sum of eᵥe_w. Pairing the two
stub lists in sorted order bounds the gap below, as before.

For another lower bound, at each vertex v of type i sending m
stubs to type j take the m smallest squared differences against
distinct vertices of type j sending at least one stub back to
type i. Exclude v itself. This is valid since neighbors are
distinct and there are no loops. Add over v. The calculation in
the reverse direction gives another bound on the same gap.
Take the largest of these three lower bounds separately for
every unordered type pair. Count the resulting product sum
twice when i and j differ and once when they coincide.

Use this upper bound on eᵀAe in the denominator above. Every
other term of the triangle_rank.md argument applies unchanged.

## Exact tests

Run python3 -B triangle_project.py. The count requiring at
least six triangles at the record threshold is as follows.

| Profile | Records | Sorted | Distinct only with sorted | Projection only with sorted | Both improvements |
|---|---:|---:|---:|---:|---:|
| 9 | 16540 | 651 | 720 | 786 | 872 |
| 14 | 3871 | 3804 | 3805 | 3805 | 3806 |

These are counts under the same retained-list and realization
hypotheses as before. The proof is informal and the integer and
rational checks use Python. This does not replace the stronger
full search for profile 14.
