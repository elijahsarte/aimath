# All rows with outlying roots and with distributed roots

**Informal theorem with exact comparisons.** Keep p≥100, the
polynomial normalization g=P exp(pT) and the derivative bound
|T'(0)|≤.1 of polynomial_flux.md. Assume there are p zeros over
f(0) counting multiplicity. Put R₀=14/15 and Sₙ=Σ aᵢⁿ. Replace
the .10 root radius condition by |aᵢ|<R₀ and the three tests

    Z = Σ |Sₙ|/p                          ≤ 1/12,
    X = Σ |Sₙ|/(pn R₀ⁿ)                   ≤ .08,
    Q = Σ |Sₙ|²/(2p² n R₀^{2n})           ≤ .03.

Then all Goodman rows are strict. Examples satisfying the new
root hypothesis include each of the following configurations.

* At least 11p/12 zeros at zero, all others of modulus ≤.50.
* At least 47p/48 zeros at zero, all others of modulus ≤.80.
* At least 159p/160 zeros at zero, all others of modulus ≤.93.
* One zero at zero and a regular (p−1)-gon centered at zero
  of radius up to .93, with sufficiently small perturbations
  of its vertices allowed.

The regular polygon case permits a simple zero with all remaining
roots far from it. The derivative requirement is unchanged.

## The effect of the three quantities

Use the notation and comparisons of polynomial_flux.md. The
Blaschke logarithmic first coefficient differs from T'(0) by
at most Z. In the weighted area argument the Poisson sum
normalized by p has upper bound

    1 + (2/p) Σ |Sₙ| ρ^{-n}

as the circle radius ρ increases to one. This tends to at most
1+1/6<11/9. The convergence follows by a geometric majorant
since all |aᵢ|<R₀. Thus the same K and derivative bounds apply.
For the product ∏(1−conj(aᵢ)z) and its inverse, the moduli on
radius R are at most exp(pRZ). Since exp(1/12)<1.1, convexity
gives exp(RZ)≤1+.1R≤1/(1−.1R). Therefore all prior comparisons
of positive offsets through 30p and of inverse coefficients persist.

In the exact flux formula, for R≥R₀, the normalized b=log|P|
differs from log R after division by p by at most X. The
subtracted sum in that formula is at most Q. The additive
half-energy error is at most X+Q≤.11<atanh(1/8).
Therefore the radial growth comparisons of polynomial_flux.md
hold from R₀ onwards, since exp(X)<9/8 also bounds the extra
factor in |P|^{1/p}/R. In passing to the mean of |A| at
x=j/(j+2p−1)≥15/16 use exp(X)≤1/(1−.1/(15/16)) in place
of the prior loss x/(x−.1), retaining the uniform tail constant.

The starting circle has changed. Its contribution to the bracket
in polynomial_flux.md is now at most

    [(1−R₀)^{-2}/√x]ᵖ (1−x)^{2p−1}
      ≤ 233ᵖ (1/16)^{2p−1}.

This decreases for p≥100. Even at p=100, adding (4/7)(16/15)
leaves the bracket below .62. The remaining comparisons are unchanged.

## Exact examples

If at most p/h zeros differ from zero and all satisfy |aᵢ|≤a,
then |Sₙ|/p≤aⁿ/h. Hence the three tests follow by comparing

    a/[h(1−a)],    −log(1−a/R₀)/h,    −log(1−(a/R₀)²)/(2h²)

against their thresholds. For the polygon write d=p−1.
Power sums vanish off multiples of d and have magnitude d aⁿ
on those multiples. Thus Z≤aᵈ/(1−aᵈ), X=−log(1−(a/R₀)ᵈ)/p
and Q=−d log(1−(a/R₀)^{2d})/(2p²). Use d≥99 and p≥100 for
strict bounds. The three quantities are continuous under small
root perturbations by local uniform convergence of the sums.

Run python3 -B research-campaign/goldman/root_spectrum.py.
The script uses the first 100 logarithm terms with a geometric
tail, checks the starting-circle loss, and reruns the earlier
kernel, integral and radial comparisons. No Lean proof.
