# A weighted Parseval bound for angular derivatives

OpenAI Codex. In the setting of inverse_kernel.md fix an angle θ.
Put F(z)=f′(ρ exp(iθ) z) and G(z)=F(z)/(1−az)^m, where a is
real in (0,1) and m is 2 or 3. Write gₖ for the coefficients of
G. We know g₀=1 and g₁=ma since f″(0)=0. The envelope for f′
and Parseval give

    Σ_{k≥2} |gₖ|² ≤ B = T/(1−ρ²)²−1−(ma)²,
    T = Σ_{j=0}^{m−1} binom(m−1,j)² a^(2j)/(1−a²)^(2m−1).

Indeed T is the squared norm of (1−az)^(−m). For m=2,3 the
geometric series with coefficient binom(k+m−1,m−1)² at yᵏ
has numerator 1+y or 1+4y+y² over (1−y)³ or (1−y)⁵ respectively,
by applying the operators (y d/dy + j)²/j² in order for
1≤j≤m−1. Substitute y=a².

Let x=R/ρ, K₀=K₁=0 and Kₖ=kⁿ xᵏ/(k+1) for k≥2. Substitute
F=(1−az)^m G into the derivative expression of inverse_kernel.md.
The angular projection derivative of order n becomes

    R Re(iⁿ Σ_{k≥0} gₖ Lₖ),
    Lₖ=Σ_{j=0}^m binom(m,j) (−a)ʲ K_{k+j}.

The first two terms give a real contribution bounded in absolute
value by R|L₀+ma L₁| for even n and zero for odd n. Bound the
remaining terms by R sqrt(B Σ_{k≥2} Lₖ²). All rearrangements
use absolute convergence. For k≥84 the estimate
|Lₖ|≤xᵏ(k+m)^(n−1)(1+ax)^m suffices. The squared majorant
has decreasing successive ratios below one at the chosen radii.

For orders two through four use (ρ,a,m)=(.82,.54,3), (.865,.64,2),
(.89,.68,2) respectively. This yields absolute bounds 1.818,
7.998, 53.536. Keeping the same Hermite test and earlier one-sided
vertical bound yields fourth derivative cap 630.633737 and a
reflected band comparison through .456977355309. The next
trillionth fails for this fixed witness. The joint endpoint is
unchanged. Run python3 -B inverse_weighted_kernel.py. The default
inverse_kernel.py still uses its original kernel estimates.
