# Independent quadrature for the strip energies

Use the four families and the tensor comparison of tensor_price.md. The
analytic hypotheses of reflected_bridge.md still apply. The only change
to the deformation is the shear magnitudes, now 3927, 3777, 1003 and
3411 in millionths for families 1, 2, 3 and 6. Run
`python3 -B research-campaign/bloch/strip_simpson.py` to check the new
matrix and quadrature data. The gain exceeds .00000556908064, giving a
conditional upper bound **.471859025632**.

Use the notation of strip_weights.md and the same expression for each
signed edge integral. Instead of bounding each parameter interval
separately, apply composite Simpson quadrature to the product of the
real part of the logarithm and the imaginary part of its derivative.
Write F for a continuous logarithm of (it−Z)/(1−it conjugate(Z)).
The distance of it to Z is at least .3 by direct testing on the parameter
segment. The denominator has modulus greater than .435, and the ratio
has modulus between .3/1.565 and 1. Thus |Re F| ≤ 2 and for j≥1,

    |F^(j)| ≤ 2 (j−1)! (10/3)^j.

Leibniz gives the bound in the code for the fourth derivative of the
product. At segment length below 1.13 and N=1024 equal intervals the
error is at most 1.13 (1.13/N)^4 times this bound divided by 180.
The code divides by 45, allowing a factor of four.

At integer scale M=10^14, the inputs x,y each have error at most 2
and each parameter node j has error at most 3. Thus d=x²+(j−y)²
has error below 30M in scale M² by |x|,|y|≤1 and |j|≤.565 in real
units. For e=(1−jy)²+(jx)² each inner expression has error below
5/M in real units, so the error in e is below 40M including the
integer division. The upper and lower atanh arguments use independent
bounds for e−d and e+d. As in edge_mass.py, the rounded power at
index j errs by at most 1+4j integer units. The 64 summands therefore
lose fewer than 192 units total including divisions. We allow 1000
and bound the geometric tail starting at exponent 129, with 257 units
added to the power. Rounding the tail down loses less than one extra
unit. Signed products select opposite denominator bounds for negative
and positive numerators.

Apply Machin's formula with alternating series at 1/5 and 1/239 for
the normalization. The omitted ends have |w|>.9 by the same invariant
disk as strip_certs.md. The integrated geometric tail estimate in
strip_weights.md actually takes coefficient less than 20, checked
directly here. The resulting upper masses are .073700460, .033707327,
.022458936 and .002395557. Combining them with the previous signed
tensor floors gives the stated bound. This is exact Python arithmetic
with an informal analytic proof, outside Lean.
