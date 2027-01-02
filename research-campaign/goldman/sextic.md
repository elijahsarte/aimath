# Goodman’s bound for bivalent sextic polynomials

**Informal proof** for every degree-six polynomial P with P(0)=0 that
takes each complex value at most twice in the open unit disk, counting
distinct preimages. Write aⱼ for its coefficients. The two remaining
rows are

    |a₃| ≤ 5|a₁| + 4|a₂|,     |a₄| ≤ 16|a₁| + 10|a₂|.

By Goodman.Global.SexticCounterexample, theorem
bivalent_sextic_counterexample_region, any violating row is third or
fourth, a₁ ≠ 0, and P has a factorization z(z−u)Q₀(z) with 0 < |u| < 1
and Q₀ an exterior quartic. Here exterior means all four roots have
modulus at least one. We use this established Lean result as input.
The deductions below are mathematical arguments outside Lean.

## Three estimates on a quartic

Normalize any exterior quartic by its nonzero constant coefficient.
It becomes ∏(1+xᵢz) with four complex |xᵢ| ≤ 1. Write S,E,F,G for
the successive elementary symmetric functions of the xᵢ, s=|S|,
Mⱼ=Σxᵢʲ and H=SE−F. In particular 0 ≤ s ≤ 4 and |G| ≤ 1.
The identities

    2E=S²−M₂,     6F=S³−3SM₂+2M₃,     3H=S³−M₃

give |F| ≤ 4/3+2s+s³/6. Put c=S/4. The centered energy is
Σ|xᵢ−c|²=Σ|xᵢ|²−s²/4 ≤ 4−s²/4. Hence

    |E| = |3S²/8 − Σ(xᵢ−c)²/2| ≤ 2+s²/4 = B(s).

Finally M₃−4c³=Σ(xᵢ−c)²(xᵢ+2c). Thus

    3|H| ≤ 15s³/16 + (1+s/2)(4−s²/4).

For s ≥ 4/13 the second coefficient 1+s/2 ≤ 15s/4, so |H| ≤ 5s.
This cancellation removes the condition on imaginary parts in strip.md.

## Choosing another value of P

If |a₃| > L |a₁| with L > 2, there is a root t of a₁+a₃t+a₅t²=0
with 0 < T=|t| < 2/L. Indeed, a₃/a₁ is minus the sum of the two
reciprocal roots counting multiplicity, with one zero reciprocal in
the linear case. The two square roots of t have the same image w under
P and lie in the disk. Consequently P(z)−w=(z²−t)Q(z) with Q exterior
by opposite_factor_exterior in Goodman.Global.PairConstraints.
This handles possible multiple roots of the saturated fiber as well.
Equivalently, any additional root in the disk counted with multiplicity
would persist under sufficiently small perturbations of w by Rouché’s
theorem. Choosing a nearby noncritical value would give three distinct
preimages.

Divide all coefficients by Q(0), which preserves the homogeneous
inequalities. With the symmetric functions now taken from Q/Q(0),

    a₁=−tS,     a₂=1−tE,     a₃=S−tF,     a₄=E−tG.

## Third row

A violation permits L=5. For s ≥ 4/13 the identity
a₃=S a₂+tH gives |a₃| ≤ 4|a₂|+5Ts, the desired contradiction.
If s ≤ 4/13, the desired right side minus |a₃| is at least

    4−s+T(3s−28/3−s²−s³/6).

This is positive at T=0. At T=2/5 its constant and higher degree
terms alone have positive sum even at s=4/13, and the linear term
is s/5. Affinity in T finishes this case.

## Fourth row

First use the zero fiber with Q₀, dividing by Q₀(0). In this
normalization a₁=−u, a₂=1−uS, a₃=S−uE and a₄=E−uF. Write r=|u|,
y=|a₂|/r. Since a₄=E a₂+uH and |E| ≤ 6, a fourth violation forces

    |H| > 16+4y.

If s ≤ 4/13, the Newton identity gives |H| ≤ (s³+4)/3 < 16.
Otherwise |H| ≤ 5s forces s > 16/5 and y < (5s−16)/4.
Using a₃=S a₂+u(S²−E) gives

    |a₃|/r ≥ s²−B(s)−sy > 4s−s²/2−2 ≥ 142/25 > 16/3.

The penultimate bound follows by monotonicity on [16/5,4].

We may therefore use the opposite pair with L=16/3. Start afresh
with its quartic and its normalization. We have T < 3/8. Write s
for this new reciprocal sum magnitude. The desired right side
minus |a₄| is bounded below by

    16Ts + 10(1−T B(s)) − B(s) − T.

This expression is affine in T and concave in s. It suffices to
check the four corners of [0,3/8] × [0,4]. At T=0 the lower bounds
are 8 and 4. At T=3/8 they are 1/8 and 41/8. This contradicts
the alleged violation and finishes the argument.

Run `python3 -X utf8 research-campaign/goldman/cubic.py` to replay the
rational comparisons and exact Gaussian grid regression. The estimates
cover complex reciprocal factors of arbitrary phase. The proof concerns
bivalent sextics and leaves the full coefficient conjecture open.
