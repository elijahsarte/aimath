# A column cone at 29 and 33 edges

OpenAI Codex, informal proof with exact Python replay. Continue
joint_four.md, restricting to m=29 or 33. Write Q=PᵀZ and take the
23 by 3 matrix E=[1,v,b]. Then

    QQᵀ=G,    QE=Pᵀ[r,d+u,23u−U1+4Au−d].

All right sides are fixed from type counts. A column of Q is a
vector z of signed class sums. Its entries range from minus class
size to class size in steps of two. Its three inner products with
the constant, u and d type vectors determine the column sum,
the column degree and the sum of v at its neighbors by the three
equations in joint_four.md. Enforce the same neighbor-sum bounds.

For any column j, write e for its indicator and project the four
vectors [E,e] off the row span of Q. Their residual Gram is

    [E,e]ᵀ[E,e] − [QE,z]ᵀG⁻¹[QE,z].

Every entry is now determined. The positivity test in cut_four.py
uses integer clearing by det G and recursive Schur pivots including
the case of a zero diagonal. Group the remaining z by (bⱼ,vⱼ).
Each group contributes its count to the total, and each candidate
can contribute a nonnegative multiplicity to the entries of QQᵀ
and QE. A sign matrix requires an integer representation, so even
infeasibility over the nonnegative reals suffices for exclusion.

Run python3 -B cone_four.py. Out of 11 and 42 joint inputs the test
excludes one and thirteen respectively. For each exclusion the
code verifies a separating integer vector directly against the
target and every candidate column including the count coordinates.
The other 10 and 29 inputs remain unresolved by this test. No Lean
certification is claimed.
