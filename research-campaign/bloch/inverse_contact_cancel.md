# Cancelling the negative part of the slope kernel

OpenAI Codex. Informal argument under the analytic assumptions
of inverse_contact_slope.md. Retain F=.4527465, λ and μ from
that comparison. We improve the global curvature bound B and
replace the lower curvature estimate in the signed integral
by a smaller allowance from a derivative bound.

## Global estimate

Price p″+p by nineteen conjugate pairs as in
inverse_contact_crosscap.md, using the coefficient (1−k)Rᵏ
at every index k≥2, R=.59. Take the separate |b₂|≤1 bound
and use Parseval at ρ=.982 on the rest. For the residual tail
from N=360 apply Cauchy to the twenty terms separately. The
squared norm with weights ρ^(−2k) is bounded above by

    20 [ Σ_{k≥N} k²(R/ρ)^(2k)
         + Σⱼ |wⱼ|² (|zⱼ|/ρ)^(2N) / (1−(|zⱼ|/ρ)²) ].

Keeping the individual radii is useful since the largest radius
has a tiny weight. The rational calculation gives
p″+p < 2.131063909482 < B=2.1311, hence q″≤K=B−F on
the branch under consideration. The candidate support points
were found by numerical quasi-Newton search.

Also |q‴|≤V=19. As in the previous lower curvature test
use the center bound .253 and Cauchy with Parseval radius
ρ=.87. The squared coefficients to sum are
R²(R/ρ)^(2k)(k³/(k+1))². From N onward replace the last
factor by k⁴ and use a geometric bound with ratio
(R/ρ)²(1+1/N)⁴.

## One signed integral

Write γ=μ/λ. At most one ray has a kernel with a negative
part. Parametrize that arc from its contact by distance u,
with endpoint at d. For f(u)=K−q″(u) along the arc we have
f≥0, f(0)≤K by minimality, and |f′|≤V. The excess over
using K for q″ in this integral is

    I = ∫₀ᵈ (u−a) f(u) du,    a=d−γ.

Put h=Vγ. If a≤0 bound f by K+Vu and observe that
∫₀ᵈ(u−a)du≤γ²/2 and ∫₀ᵈ(u−a)u du≤γ³/3, by translating
u−a into [0,γ]. For a≥γ drop the part before a−γ and
pair points at equal distance v on opposite sides of a.
Then I≤∫₀^γ 2Vv² dv=2Vγ³/3.

For 0≤a≤γ put x=a/γ. Pair up to distance a as before. The
remaining integral is at most ∫ₐ^γ v(K+V(a+v))dv. Hence

    2I/γ² ≤ K(1−x²)+h(2/3+x−x³/3)
           ≤ K+2h/3+h²/(4K).

Since 2h/3+h²/(4K)<.79 and K>h, all three cases give
I≤(K+.79)γ²/2. Thus the averaged inequality in
inverse_contact_slope.md remains valid with J=.79. This
allowance applies to the signed integral only. A pointwise
bound q″≥−.79 is unnecessary.

## Comparison

Run python3 -B inverse_contact_cancel.py for reconstruction.
The previous shifted, Hermite, western and interior results
are unchanged. The eastern component includes the new global
bound, the joint slope price and the derivative check.
With the previously validated eastern input table the exact
Python replay recomputed transfer and joint prices and passed
43 ordinary and 55 integrated leaves at .4527469. The next
test .4527470 leaves a box near (.386975,.988986). This
gives a conditional global comparison of .4527469. No Lean
promotion.
