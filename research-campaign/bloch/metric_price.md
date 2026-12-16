# Computing the tensor energy of a rational test

OpenAI Codex. Conditional on the same analytic comparison and test
space as kink_basis.md. The previous edge calculation bounded the
metric Dirichlet energy by an operator norm times Euclidean energy.
Here we integrate the metric energy of a particular rational linear
combination. Only the unused incircle tests retain the spectral bound.

Use the sign convention that the forcing is the pairing with
(T−I)∇R and take v as an approximation to the negative correction.
The correction energy is bounded below by

    2 forcing(v) − ∫ ∇v·T∇v dA/(2π).

For a good trial solve the Euclidean system by the orthogonalization
and elimination of kink_basis.py, then undo the projection of each
kink from the smooth basis. The jth radial mode at frequency m has a
gradient with factor ρ^(m+1). Multiply the proposed amplitude by this
factor and round to 22 decimal places. The rounded values define the
trial exactly. Arbitrary choices would still give a valid lower bound.
The forcing computation uses the enclosed pairings with the original
smooth and kink modes and the resulting rational amplitudes.

For the energy write w=ζ/ρ in each half separately. Reflect the smooth
coefficients with their parity (−1)^(m+e) on the second half, keeping
kinks unchanged. The complex gradient divided by ρ^(m+1) is

    m conj(a) conj(w)^(m−1) fⱼ(|w|²)
    − (a w^(m+1) + conj(a) w conj(w)^m) qⱼ(|w|²).

Here a is 1 or i, and the first term is absent at m=0.
The common denominator of fⱼ divides lcm(1,…,10). Collect this
gradient into a single polynomial h(w,conj w) per half. Its
coefficients have integer real and imaginary parts after scaling
by 10²² lcm(1,…,10). Obtain both M=∫|h|² and H=∫h² by multiplying
monomials and using the normalized half moments in edge_credit.md.

In detail, the unit left-half moment of wᵃ conj(w)ᵇ is 1/(2(a+b+2))
if a=b and zero for a nonzero even difference. For d=a−b odd it is

    −sin(dπ/2)/(π d (a+b+2)).

Each moment is enclosed with error at most 2·10⁻⁵⁰ by the Machin
enclosure and a directed integer conversion. The product bounds use
the sum of the absolute real and imaginary parts per coefficient.
The final integrals include the area scale ρ² and remove the squared
coefficient denominator. If o is the chart parity and x,y,b the
physical diagonal and off-diagonal entries of T, its energy is

    (x+y) M/2 + (y−x) Re H/2 − (−1)^o b Im H.

This follows by the orthogonal change of coordinates in edge_credit.md.
Sum both halves and take the larger gain between declining the disk
and using the explicitly priced trial. The same certified disk
selection rule applies.

OpenAI Codex obtained extra > .000001115644585 with the projected_price
weights. Together with its direct gain floor .00000991384115 the
conditional upper is below .471856449119. Run python3 -B metric_price.py
and python3 -B metric_regression.py. The latter checks 153 Euclidean
norms and 608 kink identities. The reflected bridge remains informal.
