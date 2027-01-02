# Bivalent polynomials through degree seven by signed area

**Informal proof with rational interval checks.** For a polynomial P of degree at most seven taking each value at most twice in the open unit disk, the third and fourth rows of Goodman's inequality hold,

    |a₃| ≤ 5|a₁| + 4|a₂|,     |a₄| ≤ 16|a₁| + 10|a₂|.

Together with seventh.md this gives all rows for degree seven. The analytic argument and the coverage checker are outside Lean.

## Reduction and the area inequality

Subtract P(0). A strict violation persists on replacing P(z) by P(ρz) for ρ sufficiently close to one from below. Thus assume P has no zeros on the circle. Its zeros inside, counted with multiplicity, number at most two by the perturbation argument in sextic.md. If there is only the simple zero at zero, divide P by a₁z, leaving a product of six factors 1+xᵢz with |xᵢ|<1, padding by zeros if necessary. Write s for the magnitude of their reciprocal sum Σxᵢ. Then |a₃/a₁| ≤ (s²+6)/2 ≤ 5+4s for 0≤s≤6 by Newton's identity and convexity. For s≥2/5 the binomial bound 20 suffices in row four. For s≤2/5 Newton gives |a₄/a₁| ≤ (s³+18s+12)/6 < 16.

Otherwise rotate the variable and divide by a nonzero scalar so that

    P=z(z−r)Q,   Q=∏(1+xᵢz),   0≤r<1,   |xᵢ|<1,   1≤i≤5.

Allow r=0 for a double zero. Define H=((1−rz)Q)^(−1/2) with H(0)=1, analytic on a neighborhood of the closed disk. Write hⱼ for its Taylor coefficients. Then

    P = [z(z−r)/(1−rz)] / H².

For the oriented curve w=P(e^{iθ}) the integral of |w|⁻¹ d arg w is nonnegative. Indeed its winding number N about points off the curve counts preimages in the disk with multiplicities by the argument principle, hence is at most two, and equals two near zero. Subtract the curve from two positive traversals of a large enclosing circle of radius L. The resulting cycle has zero winding near the origin and nonnegative winding elsewhere. Its integral is nonpositive by Green's theorem with winding numbers, since the exterior derivative of |w|⁻¹ d arg w is −|w|⁻³ times planar area. One can cut the form off near zero where the cycle has winding zero. Thus the original integral is at least 4π/L.

On the unit circle |w|⁻¹=|H|², and the bracketed Blaschke product has argument derivative 1 plus the Poisson kernel at r. Substituting and integrating the absolutely convergent series gives

    Σ_{n≥1}(n−1)|hₙ|² ≤ 1 + Σ_{0≤i<j} r^{j−i} Re(hⱼ conj(hᵢ)).       (1)

In fact the contribution from the logarithmic derivative of H after averaging is −2Σ n|hₙ|². This inequality uses no degree restriction apart from the factorization.

## A computable disk for h₂

Let Vₘ=Σ_{i≤m} r^{m−i}hᵢ, so Vₘ=hₘ+rVₘ₋₁. Bound the right side interactions in (1) involving j>m minus their diagonal costs by Kₘ|Vₘ|². Start at m=5. Within the tail n≥6, the off-diagonal terms are at most r/(1−r) times the squared tail norm by 2ab≤a²+b². The interactions with indices at most five are bounded by |V₅| times the tail norm times r/√(1−r²). Completing the square gives

    K₅ = r² / [4(1−r²)(5−r/(1−r))].

Then for m=5,4,3 maximize

    −(m−1)|hₘ|² + r Re(hₘ conj(Vₘ₋₁)) + Kₘ|hₘ+rVₘ₋₁|²

over hₘ to obtain Kₘ₋₁ = r²[Kₘ+(1+2Kₘ)²/(4(m−1−Kₘ))]. For 0≤r≤16/25 denominators are positive, all K are increasing and K₂<1 by the right endpoint calculation. With k=K₂, λ=r(1+2k)/(2(1−k)), V=V₁, complete the square in h₂. Thus

    |h₂−λV| ≤ D,    D² = (1+r Re h₁+k r²|V|²)/(1−k) + λ²|V|².       (2)

## Restricting a violation

Write S,E,F for the first three elementary symmetric functions, s=|S|, Y=|1−rS|, Mⱼ=Σ xᵢʲ. Then a₁=−r, a₂=1−rS, a₃=S−rE, a₄=E−rF. Newton and the centered estimate in seventh.md give

    |E|≤B=5/2+3s²/10,   |F|≤10,   |S²−E|≤(s²+5)/2,   |SE−F|≤(s³+5)/3.

By writing a₃=S a₂+r(S²−E) or a₄=E a₂+r(SE−F), a violation in its respective row implies

    r(s²−5)>2(4−s)Y,      or      r(s³+5−48)>3(10−B)Y.               (3)

These force s>√5 in row three and s³>43 in row four. The direct bounds s+rB and B+10r on the two coefficients, with Y≥rs−1, also require respectively

    s+4>r(5+4s−B),       or      10+B>r(6+10s).                    (4)

Both force r<16/25 by concavity of right side minus left at r=16/25 on [11/5,5] and the endpoint checks.

## Exclusion by rational subdivision

Let S=s exp(iθ), c=cos θ. Then

    h₁=(r−S)/2,   V=(3r−S)/2,   h₂=S²/8+M₂/4−rS/4+3r²/8.

Since Re(exp(−2iθ)M₂)≥2s²/5−5 by Cauchy on the real projections of xᵢ, the real projection of (2) requires

    9s²/40−5/4−rsc/4+3r²(2c²−1)/8 + λsc/2−3λr(2c²−1)/2 ≤ D.    (5)

Row three also has a direct disk bound. Put A=1+r²/2−rλ. Expanding gives

    a₃=2r(h₂−λV)+AS−3rS²/4+3r²λ−3r³/4.

The last two scalar terms sum to a nonnegative quantity since λ≥r/2. Consequently a third violation needs

    5r+4Y < 2rD+s√((A−3rs/4)²+3Ars(1−c)/2)+3r²λ−3r³/4.          (6)

Replay with python3 -B research-campaign/goldman/area.py. The script subdivides [0,16/25] × [2,5] × [−1,1] cyclically, retaining both closed halves whenever the current box is unresolved. It rejects every box using (3)–(6), with (6) used only for row three. Square roots are rounded outwards using integer square roots at scale 10⁷. It uses Y²=(1−rs)²+2rs(1−c) and |V|²=(s²+9r²−6rsc)/4. Clipping the upper radicand of D at zero is safe because actual feasible data have nonnegative D². The final cover has 627 and 36 leaves respectively.
