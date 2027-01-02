# Transport of a certified correction to a different shear choice

OpenAI Codex. Work on the common source disk with the reflected
geometry and regular-value assumptions of flux.md and
reflected_bridge.md. Keep the same strips but change the seven
amplitudes. Use A and B for the old and new conductivity tensors,
which equal the identity off the strips. All area integrals below
are normalized by 2π. For T=A,B define

    F_T(v) = ∫ ∇v·(T−I)∇R,       ‖v‖_T² = ∫ ∇v·T∇v,

where R=−log|z| on the source. The comparison uses the same test
space for both tensors. In particular the old correction lower
bound E need only certify a dual norm squared of F_A at least E.
The correction equation in flux.md identifies that dual norm
with the energy. Equivalently take a sequence of old tests with
the certified pairing-to-energy ratio.

## Transport inequality

Suppose A≥I/C and let m>0. For the operator norm write

    κ ≥ ess sup ‖B−A‖,
    D ≥ ∫ ‖(B−I)−m(A−I)‖² |∇R|².

Then ‖v‖_B²≤(1+Cκ)‖v‖_A². Cauchy–Schwarz gives
|F_B(v)−m F_A(v)|≤√(CD)‖v‖_A. Taking the dual norm in the
old metric before changing the denominator gives

    ‖F_B‖²_{B,*} ≥ max(0,m√E−√(CD))²/(1+Cκ).

This transports the whole test family without changing domains
or approximating its individual solutions. It does not assume
that the correction vector is linear in the amplitudes.

## Using finite incidence patterns

For a signed pattern p take d_p to be an upper bound on the norm
of the residual (B−I)−m(A−I), and set

    δ_i = max_{p involving i} d_p² / Σ_{j in p} a_|j|²,

where a are the old signed amplitudes and zeros do not count.
Thus d_p²≤Σ_{j in p} δ_|j| a_|j|². Integrating against |∇R|²
and summing the strip masses gives

    D ≤ 6 Σ_i δ_i a_i² M_i,

where M_i is the mass upper bound per strip from local_price.py
in its original units of 10⁻⁹. This accounts for simultaneous
overlaps because each local summand is nonnegative. The strip
labels and their membership on the source are unchanged. The
change to flat coordinates conjugates both tensors by the same
rotation, preserving the residual norm.

For a symmetric matrix with entries u,v,v,w its norm is
|u+w|/2+√(((u−w)/2)²+v²). Use directed rational endpoints
for both differences and sums on each of the 106 patterns.
The determinant-one property and trace check provide C=1.025.
Take the new signed millionths (6356,9380,7247,1124,3420,3132,−1223)
and m=1.03823. A quadratic model of the old linear variation
and total gain suggested this scale. The actual test requires
only the stated inequalities and a fresh signed_direct check
including shape, determinant and all mixed interactions.

## Mixed-face comparison in the old metric

Put S=(B−I)−m(A−I). If B≤gA and D bounds the integral of
∇R·S A⁻¹ S∇R, Cauchy–Schwarz for A gives

    ‖F_B‖²_{B,*} ≥ max(0,m√E−√D)²/g.

The matrix S A⁻¹ S is positive semidefinite. For A with entries
x,y on the diagonal and b off it, the entries of A⁻¹ are y,x,−b
because det A=1. This gives the three products in residual().
We check the two diagonal entries and determinant of gA−B on
all 106 incidence patterns. The dyadic upper g is certified by
these exact strict inequalities.

Each singleton strip supplies its total radial mass and the real
and imaginary parts of its complex second moment. The tensor
pairing for a matrix with entries a,d,e is one half of the
trace times the radial mass, plus the real part of
(a−d−2ie) times the second moment. Sum the singleton terms
over the six reflected images. On each of the 78 mixed faces
subtract its constituent singleton tensors from its full tensor
and price the resulting difference there. Use both endpoints
for the signed mixed contribution. The tighter singleton moment
intervals are obtained by retaining both endpoints of the
positive-tail estimate in precision_direct.py.

The scaled test uses the 522-edge correction certificate of
mask_table.md as its anchor. Its new direct term uses the same
tightened moment intervals, including the upper imaginary
endpoint for the negative amplitude. Shape and determinant
checks come from signed_direct at the new weights. All analytic
assumptions are as in the reflected bridge and flux arguments.

Run python3 -B transport.py for the pointwise comparison. It gives
a conditional upper of .471856235199 even with the earlier correction
certificate. Run python3 -B mixed_transport.py for the mixed-face
comparison and tighter strip gain. The correction exceeds
.000001722887335, the total gain exceeds .000011490168875, and the
conditional upper is **.471856231714**.

## Further scale refinement

The optional numerical sweep in transport_search.py selected signed
millionths (6336,9351,7224,1121,3409,3123,−1219) and multiplier 207/200.
The default replay uses those fixed inputs and checks their shape,
direct gain, mixed-face price and additional cancellation exactly.
The result is a conditional upper below **.471856231552**. The
sweep is a proposal mechanism for the exact check.
