# Goodman from a nonnegative Cayley numerator

OpenAI Codex. Informal theorem. Let (Q) be a polynomial of degree
(2p) and suppose its restriction to the right half-plane has
valence at most (p). Set

[
  F(z)=Q((1+z)/(1-z))-Q(1),qquad
  A(z)=(1-z)^{2p}Q((1+z)/(1-z)).
]

If the coefficients of (A) are nonnegative real after multiplication
by a common unit complex number, then every Goodman row of (F)
holds using only the term at (p). The proof uses the finite valence
of (Q) directly. A pole at one is part of the hypothesis.

## The trace of the roots

Write (d=2p), (q_d) for the leading coefficient of (Q), and (S)
for the sum of its roots. For large real (R), solve
(Q(zeta)=q_d(iR)^d). Dividing by (q_d R^d) gives a holomorphic
equation in (u=zeta/R) and (x=1/R). At (x=0) its roots (u_0)
are the distinct (d)-th roots of (i^d). In each branch the
first derivative in (x) is (S/d). In particular the two branches
starting at (u_0=i,-i) give

[
  zeta=pm iR+S/d+O(1/R).
]

The other branches give exactly (p-1) roots in each half-plane
since they occur in antipodal pairs at (x=0). If (Re S>0), the
two displayed branches both enter the right half-plane, contradicting
(p)-valence. Thus (Re Sle0).

From the two highest powers of (Q), (A(1)=q_d2^d) and
(A'(1)/A(1)=(d+S)/2). Under the positivity hypothesis this ratio is
real, hence the mean degree under the numerator coefficients is at
most (p).

## A binomial comparison

More generally let (A(z)=sum_k a_k z^k) have nonnegative real
coefficients, (sum_k a_k>0), and (sum_k k a_kle psum_k a_k).
Take any integer (2le dle 2p). For (nge p) write
(b_n=[z^n]A(z)(1-z)^{-d}), and set
(W_k=inom{n+d-1-k}{d-2}) for (kle n+1), zero otherwise.
The sequence (W_k) decreases weakly. Pairing the two orientations
of each ordered pair of indices gives
[
 left(sum_k a_kight)left(sum_k ka_kW_kight)
 -left(sum_k ka_kight)left(sum_k a_kW_kight)
   =rac12sum_{k,l} a_ka_l(k-l)(W_k-W_l)le0 .
]
A binomial ratio, including the last index (k=n+1), gives
[
 (n+d-p)b_n-(n+1-p)b_{n+1}=sum_k (p-k)a_kW_kge0 .
]
Iteration yields
(b_{p+j}le b_pinom{j+d-1}{d-1}le b_pinom{j+2p-1}{2p-1}).
The last factor is precisely the Goodman weight at (p).
Subtracting (Q(1)) changes only the constant coefficient. For (pge2)
in the Cayley theorem the inequalities are strict unless (A) is
a multiple of (z^p). In fact a strict mean bound gives a strict
first comparison. At mean (p) and with two or more supported
degrees, the least has positive weight and a larger degree has
strictly smaller weight because (d-2>0). Monomial (z^p) gives
the expected Koebe power.

## A sufficient condition for the valence hypothesis

One source of examples is a real-rooted (Q) with nonzero roots
(a_i) and (-b_j), where (0<a_i,b_jle1). This guarantees
nonnegative coefficients of (A) up to a unit scalar because its
linear factors have the form ((1-v)+(1+v)z) with (|v|le1).
A sufficient angle condition is
[
  sum_j b_j/(b_j^2+y^2)-sum_i a_i/(a_i^2+y^2)ge0
           quad	ext{for all real }y .
]
Its left side is the angular derivative of (Q(iy)) with respect
to (y). The boundary of the right half-plane is oriented downward.
Along a generic outward ray in the value plane, each crossing of
(Q(imathbb R)) therefore enters the left side of the oriented
image curve. Locally this follows by the positive Jacobian of (Q)
at the crossing and the nonzero angular derivative. The count of
interior preimages increases by one for each crossed branch, and
is constant elsewhere. Indeed roots stay in a bounded set for
values in a compact set and can enter or leave only on the boundary.
The angular derivative is rational and has finitely many zeros
unless identically zero. In that latter case the image of the
boundary stays on a single ray, so generic rays have no crossings.
For all generic rays there are exactly (p) interior preimages
at sufficiently large radius, by the antipodal leading-term
asymptotics away from the boundary direction. The resulting upper
bound extends to all values by persistence of a finite family of
distinct roots in disjoint disks.

For example, (Q(zeta)=(zeta-1)^m(zeta+eta)^{2p-m})
satisfies the angle condition whenever (1le mle p) and
(m/(2p-m)leetale1), by putting the two fractions over a common
denominator and comparing each numerator coefficient. It gives
examples with vanishing order smaller than (p).

## Exact checks

Run python3 -B cayley_positive.py. It checks the trace identity
and binomial recurrence on real root multisets with rational entries.
For the valence screen it clears the positive denominator of the
angular derivative and checks nonnegative numerator coefficients.
It independently tests the covariance comparison on numerator
coefficient grids. The complex analytic statements are informal.

The replay passed 1,930 rational root profiles and 10,462 coefficient
profiles. Each assertion uses exact arithmetic.
