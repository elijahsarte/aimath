# Bivalent degree nine, third and fourth rows

**Informal proof.** Continue from area.md, with the outer inverse square root H and coefficients hⱼ. All notation is as there. If the simple origin is the only zero inside, use |a₃/a₁|≤(s²+8)/2≤5+4s for 0≤s≤8. For row four use (s³+24s+16)/6≤16+10s on [0,4] by convexity and binom(8,3)=56 beyond.

## Seven exterior factors

With a saturated pair at 0,r let s=|S|≤7. Write Z=M₂−S²/7 and W=M₃−S³/49. With m=S/7 the centered identities Z=Σ(xᵢ−m)² and W=Σ(xᵢ−m)²(xᵢ+2m) give

    |Z| ≤ 7−s²/7,   |W| ≤ (1+2s/7)(7−s²/7),
    E=3S²/7−Z/2,    F=5S³/49−SZ/2+W/3.

In particular |E|≤B=7/2+5s²/14, while |F|≤35 by counting. As in area.md, a violation of row three needs

    r(s²−3)>2(4−s)Y,       s+4>r(5+4s−B),

and a violation of row four needs

    r(s³+7−48)>3(10−B)Y,    10+B>r(10s−19).

Thus s>√3 in the first case and s³>41 in the second. By the centered identities and Y=|1−rS|,

    |a₃|≤(3s/7)Y+4s/7+r(7−s²/7)/2,
    |a₄|≤(7/2+3s²/98)Y+16s²/49+r(1+2s/7)(7−s²/7)/3.

Indeed the two leading terms of a₄ combine as S²(5(1−rS)+16)/49. For r≥3/5 set q=1/r≤5/3. The first inequality and Y/r≥s−q give

    (|a₃|−4Y)/r ≤ 5s²/14−4s+7/2+(4+s/7)5/3 <5

by convexity on [17/10,7]. Similarly if r≥1/2 and s≥3 then

    (|a₄|−10Y)/r ≤ 32s²/49−5(s−2)+7 <16

by convexity on [3,7]. Hence the search radii are at most 3/5 and 1/2 respectively. The first terms of (5) in area.md are now 11s²/56−7/4. The third-row direct bound (6) is unchanged.

## A joint disk for two coefficients

Retain the square from the step m=3 of the tail recurrence from area.md. With V=(3r−S)/2, k=K₂, and λ,D as there, set

    μ=r(1+2K₃)/(2(2−K₃)),   γ=(1−k)/(2−K₃).

The stronger constraint is

    |h₂−λV|²+|h₃−μ(h₂+rV)|²/γ ≤ D².

Since P=z(z−r)/[(1−rz)H²], expanding the fourth coefficient gives

    a₄=(1−r²)(3h₁²−2h₂−2rh₁+r²)+r(4h₁³−6h₁h₂+2h₃).

With h₁=(r−S)/2 and the joint disk, Cauchy gives

    |a₄|≤|A S³+B' S²+C S+D'|+D√(|−2−r²+2rμ+3rS|²+4r²γ),

where

    A=−r/2,
    B'=3(1+r²)/4−3rλ/2,
    C=−r/2−r³+(1+5r²)λ−rμ(λ+r),
    D'=3r²/4−r⁴/4−(2+r²)3rλ/2+3r²μ(λ+r).

In the checker, multiply the cubic by exp(−2iθ) for S=s exp(iθ). Its real and imaginary parts become B's²+(A s³+C s)cos θ+D'cos(2θ) and (A s³−C s−2D'cos θ)sin θ. All coefficient intervals use monotonicity of the tail constants, with 0 and the upper endpoint allowed for μ and 1/(2−K₃) an upper bound on γ.

Run python3 -B research-campaign/goldman/ninth.py. Exact rational bisection covers 4,519 third-row and 795 fourth-row leaves. This proves neither unrestricted analytic valence nor any result in Lean.
