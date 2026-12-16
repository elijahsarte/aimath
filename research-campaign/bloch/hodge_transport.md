# Subtracting divergence-free tests from the transport error

OpenAI Codex. Informal argument within the common-source setting of
transport.md. Write A for the old conductivity, S for the residual
tensor B−I−m(A−I), and D for the available upper bound on
∫∇R·S A⁻¹ S∇R. For any compactly supported test ψ and the positive
quarter turn J, the field J∇ψ has zero distributional divergence.
It is therefore orthogonal to gradients in the ordinary pairing.

Equip vector fields with inner product ∫f·A⁻¹g. The residual against
gradients is unchanged if S∇R is replaced by S∇R−c J∇ψ. Optimize c
by completing the square. The subtraction from the upper bound D
is at least the square of the pairing ∫∇ψ·Jᵀ A⁻¹ S∇R divided by
∫∇ψ·A∇ψ, since Jᵀ A⁻¹ J=A for symmetric determinant-one A.
The denominator is additive on disjoint disks. Thus cancellation
credits from disjoint supports may be added.

On a flat transformed tile put K=Jᵀ A⁻¹ S. For harmonic R the
skew-symmetric and trace parts of K do not contribute to
div(K∇R). If A has diagonal x,y and off-diagonal b, and S has
diagonal a,d and off-diagonal e, the complex coefficient
of the traceless symmetric part of K is

    ((x+y)e−b(a+d) + i(xd−ya))/2.

Derive it directly by multiplying the matrices. This allows the
constant-tensor disk formula of disk_blocks.md to price cancellation
with metric A and the new forcing coefficient. The sign of the
forcing is immaterial for the squared energy. Under a reflected
chart the quarter turn changes sign, again leaving the energy
unchanged. The incircles of distinct tiles have disjoint interiors.

hodge_transport.py evaluates the first eight harmonic modes on the
672 active incircles, rounding every contribution downward. It also
compares the matrix identity with explicit rational products.

For the first transported candidate the full exact replay
python3 -B hodge_transport.py --full passed. The energy subtracted
from the squared comparison error exceeds .000000000000004090761376.
The resulting conditional upper is **.471856231711**.
