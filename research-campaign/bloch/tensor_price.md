# Integrating both tensor components

This refinement of strip_width.md uses the real and imaginary parts
of the very same analytic line integral. The assumptions on geometry
and Green comparison are unchanged. The arithmetic gives a conditional
upper **.471859037278**.

Let e be a strip tangent and f its counterclockwise unit normal. Set
J=efᵀ+feᵀ and L=2ffᵀ−I. Reuse β=.7501. Take amplitudes, in millionths,
(3910,3750,995,0,0,3400,0), with the same signs and transverse
corrections as in strip_width.md. In each of the 106 possible patterns,
verify the positive determinant, circumradius ratio ≤1, and

    det(A) A⁻¹ A⁻ᵀ − I
      ≤ Σ [−(a+βa³)J + a²(K I + h L)].

Here (K,h)=(.500012,.2501) except in family 3 where they are
(1.12377,0). For inactive labels a is zero. This exact comparison
keeps the anisotropic part of the diagonal term and the cubic
off-diagonal term. The derivative perturbation has operator norm
less than .012, so the same straight homotopy applies.

In a horizontal strip write Z for the source coordinate as a function
of X+iY, and W=Z'/Z. The two components of the gradient of −log|Z|
are (−Re W, Im W). Hence the J and L quadratic forms yield
−Im(W²) and −Re(W²) respectively. Under rotation these formulas hold
in the corresponding rotated frame. Reflection in the vertical axis
preserves the real integral and reverses the imaginary one, so each
pair has equal contributions after reversing the shear sign on the
mirror. In particular, using m for the upper Green mass, l for the
negative imaginary integral lower bound and r for the real integral
lower bound (both normalized by 2π), the gain is at least

    6 Σ [(a+βa³)l + a²(hr−Km)]

over positive amplitudes.

strip_certs.py now returns the complex midline term before taking
its imaginary part. For odd tiles conjugate the entire complex term.
The same Cauchy and infinite-end bounds hold in absolute value.
strip_tensor.py bounds both components, using the smaller quotient
at the two π endpoints for the real lower bound. The four lower
real bounds in the order of nonzero amplitudes are −.014576537,
−.006260168, −.003961763 and −.000503198. The gain exceeds
.0000055444004. The inverse midpoint recurrence in strip_certs.py
also proves α<.471861653452682, used for the final comparison instead
of taking an external numerical normalization as input.

Run python3 -B research-campaign/bloch/strip_tensor.py and
python3 -B research-campaign/bloch/tensor_price.py after the strip
family checks. Original width and isotropic tests are retained as
special cases of the matrix routines. No Lean claim about the new
geometric or numerical estimates.
