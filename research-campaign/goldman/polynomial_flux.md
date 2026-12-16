# Exact flux cancellation and a radius of one tenth

**Informal theorem with exact arithmetic checks.** Let p≥100 and
let f be at most p-valent and analytic on the open disk. Suppose
f−f(0) has p zeros counting multiplicities in |z|≤s=1/10.
Let P=∏(z−aᵢ) be their monic polynomial, and normalize

    g=(f−f(0))/c=P A,    A=exp(pT),    T(0)=0.

If |T'(0)|≤.1, every Goodman row is strict. Here the derivative
condition concerns the residual factor after polynomial division.
The kernel.md normalization instead uses division by a Blaschke
product. The two first logarithmic coefficients differ by at
most s. Both results remain available.

## Cancellation in the logarithmic energy

Write b=log|P|, v=Re T, u=b+pv and Sₙ=Σ aᵢⁿ. On |z|=R>s,

    b=p log R − Re Σ Sₙ z^{-n}/n,
    R ∂νb=p + Re Σ Sₙ z^{-n}.

The flux bound in shifted.md applies to u. In its expansion (2)
the mixed contribution vanishes exactly, since by the second
series ∮ v ∂νb=πΣ v(aᵢ). The normalized flux is therefore

    ∮ u ∂νu/(2πp²)
      = log R − Σ |Sₙ|²/(2p² n R^{2n}) + (1/2) Σ n|Tₙ|² R^{2n}.

On the other hand the flux is at most max u/p, which is at
most log R+log(1+s/R)+max v. Using |Sₙ|≤p sⁿ gives

    (1/2) Σ n|Tₙ|² R^{2n} ≤ max v + atanh(s/R).              (1)

This identity does not require a small first derivative or large p.
It is useful because the additive error stays small at radii close
to one, without a term for evaluation of T at the roots.

## Short and middle comparisons

Use the independent-radius kernel criterion (3),(4) in kernel.md
with α=.67. Put B=1/A. The corresponding Blaschke logarithm L is
T+p⁻¹ Σ log(1−conj(aᵢ)z), so |L'(0)|≤.2. The area comparison gives

    M_A(R) ≤ [(1−D)^{-2K/λ}/(1−sR)]ᵖ,
    M_B(R) ≤ [(1+D)^{2K/λ}(1+sR)]ᵖ,

with K=(1+s)/(1−s)=11/9 and
D=.2λR/2 + √(Σ_{n≥2} λ R^{2n}/(2n−λ)).
For the endpoint value of K, prove the comparison first for
every K' greater than K, then let K' decrease to K.

For λ=2, if D≤zR, both maxima are bounded by

    exp{pR [Kz/(1−zR)+s/(1−sR)]}.

Use x=2j/p for j≤p/20 and y=2k/p for 1≤k≤p/20. The bracket
is below .49 with z=.301 since R≤.1. The ratio of the left
side of (3) to the binomial Dⱼ is at most
(exp(.98)/4)ʲ j!/jʲ<α. On the inverse side use
binom(2p,k)≥(1.95p)ᵏ/k!, so y^{-k}M_B(y)/binom(2p,k)
is at most .69ᵏ·2^{1−k}. Multiplying by α(k+1)·20/19
still gives less than one, as checked at k=1 and decreasing.
For k=0 the comparison holds directly.

For p/20<j,k≤p/4 use the radii j/p and k/p respectively,
applying each estimate independently. With z=.46 the bracket
is below .75 and exp(.75)<2.12. Thus the two ratios above are
at most 2·.53ʲ and 2·.61ᵏ, using binom(2p,k)≥(1.75p)ᵏ/k!
on the inverse side. Check at j=6 and k=6, since p≥100 and
α(k+1)·4/3 times the second bound decreases thereafter.

For larger positive offsets the following table lists the radius,
area parameter and bound on M_A^{1/p}. Round both endpoints down.

| j range | x | λ | bound |
|---|---:|---:|---:|
| p/4 to p/2 | .35 | 2 | 1.4 |
| p/2 to p | .5 | 2 | 2 |
| p to 4p | .6 | 1.5 | 2.6 |
| 4p to 15p | .8 | 1 | 9 |
| 15p to 30p | .9 | .6 | 42 |

The script checks the growth bounds and all 1,000 endpoints for
100≤p≤199. Log concavity and addition apply as in kernel.md
by repeatedly splitting off 100, a multiple of four.

For k≥floor(p/4) use y=.5 and M_B(y)≤1.58ᵖ. Repeat the
proof for V(p,k) in kernel.md with 1.58 in place of 1.37.
At k=p−1 the changing numerator ratio is at most
2·1.58·(101/100)²<7/2. At k=floor(p/4) the step of four
has numerator ratio at most 2·1.58⁴·(27/26)·(26/25)<8·1.7.
Both base comparisons for p=100 through 103 pass.

## The late comparison with the smaller flux error

For R≥.8 all radii used by the averaged logarithmic energy
comparison in two_thirds.md are ≥.8. With multiplier at most
one, (1) costs at most atanh(1/8) in the bound on max v.
Thus the radial bounds in tenth.md apply to max |g|^{1/p}
with factor

    F=exp(atanh(1/8))(1+1/8)=√(9/7)·9/8,

where the last factor accounts for P. Fix j≥30p, m=2p−1
and x=j/(j+m)≥15/16. Use a=.610 if x≤.999 and .661
otherwise. Throughout .8≤R≤x the bound is
F a √R (1−R)^{-2}. The circle mean J_g satisfies
R J_g'≤p max |g|. At .8 the initial bound is (25 F a)ᵖ,
so integration gives

    J_g(x) ≤ xᵖ (F a/√x)ᵖ (1−x)^{-m}
             [ (25/√x)ᵖ (1−x)ᵐ + p/(mx) ].

Here a/√x≤.662 as before. Bound 25/√x by 26. The bracket
is below .62 by checking p=4 at x=15/16 and monotonicity.
Since J_A≤J_g/(x−s)ᵖ and every y≤.5, the adjusted positive
comparison from (2) of kernel.md follows from

    3·.62·e √(2p) [ .662 F/(1−16s/15) ]ᵖ < .67.

It holds at 100 and decreases thereafter. This closes the proof.

Run python3 -B research-campaign/goldman/polynomial_flux.py for
the rational checks including the derivative, integral and 567
prior radial cells. This is not a Lean verification. The existence
of the required p nearby preimages of f(0) is a genuine restriction.
