# Signed area for arbitrary valence and a coefficient gap

**Informal analytic theorem.** Let p,d≥1 be integers. Suppose f is analytic on the open unit disk, takes each value at most p times, and has the expansion

    f(z)=bₚ zᵖ A(z),     A(z)=1+Σ_{j≥d} cⱼ zʲ,     bₚ≠0.

Then |c_d|≤2p/d and equality occurs precisely for

    A(z)=(1−ω zᵈ)^(−2p/d),     |ω|=1,

with the branch having value one at zero. More generally write M=Σ|cⱼ|² and T=Σj|cⱼ|² over d≤j<2d. Then

    T² ≤ 4p² M.

For d≥2 this argument also gives all Goodman's rows with p<n<p+3d, strictly. For d=1 it gives the sharp row n=p+1. No restriction to polynomials is imposed.

## Weighted signed area

Scale bₚ to one. Valence counts with multiplicity here because any excess would persist in small disjoint disks under perturbation, giving excess distinct roots at a nearby regular value. Such values exist since the critical points are discrete and countable. Hence A is zero-free. Take a real parameter 0<λ<2d and write

    H=A^(−λ/(2p))=1+Σ_{j≥d} hⱼ zʲ.

On |z|=ρ<1 the image curve w=f(z) has winding number p about points close to zero and between 0 and p elsewhere off the curve. Its integral of |w|^(−λ/p) d arg w is nonnegative. Indeed subtract this curve from p traversals of a sufficiently large circle. The resulting nonnegative winding vanishes near zero, so Green's theorem with winding numbers applies after cutting the form off near zero. Its exterior derivative away from zero is −(λ/p)|w|^(−λ/p−2) times planar area. Thus the original integral is at least that of the outer circle with multiplicity p.

The weight on |z|=ρ equals ρ^(−λ)|H|². The angular derivative of arg f is p−(2p/λ) Re(zH'/H). Substitute and integrate the convergent power series. Orthogonality gives

    Σ_{j≥d} (2j−λ)|hⱼ|² ρ^{2j} ≤ λ.

All weights are positive. Take ρ up to one. For j<2d with j≥d we have hⱼ=−λ cⱼ/(2p), so λ(2T−λM)≤4p². If M>0 set λ=T/M to get the joint assertion. Zero mass is immediate. In particular M≤4p²/d² as T≥dM.

## Extremizers and stability

At λ=d the first term alone gives the sharp bound. Equality forces all hⱼ with j>d to vanish, giving the stated family. Conversely put g=gcd(p,d), m=p/g, k=d/g. For this family,

    f(z)^k = [zᵈ/(1−ω zᵈ)²]^m.

The map v↦v/(1−ωv)² is injective on the disk since equal images imply (v−u)(1−ω²vu)=0. For each nonzero target value of f, at most m values of zᵈ can therefore occur. Among the d possible lifts of each, rotating by a dth root of unity multiplies f by its pth power, so at most g lifts give the prescribed target. Thus the valence is at most mg=p. Zero is immediate.

For the same power λ=d, Cauchy gives quantitative stability. With δ=1−d²|c_d|²/(4p²), on |z|=ρ<1,

    |H(z)−1+(d/(2p)) c_d zᵈ|² ≤ dδ Σ_{j>d} ρ^{2j}/(2j−d).

## Consequences for the actual Goodman weights

The only nonzero initial coefficient is bₚ, whose multiplier at n=p+j is binom(2p+j−1,j). For d≤j<2d the one-term inequality with λ=j gives |cⱼ|≤2p/j. This suffices, with equality possible only at j=1. For 2d≤j<3d use λ=d. Series multiplication gives

    hⱼ=−d/(2p) [cⱼ−(1+d/(2p))/2 Σ_{i=d}^{j−d} cᵢ c_{j−i}].

Both indices in the convolution lie below 2d. Its absolute value is at most M by Cauchy. Since |hⱼ|²≤d/(2j−d), this gives

    |cⱼ| ≤ p(2p+d)/d² + 2p/(√3 d).

For d≥2 the right side is below p(2p+3d)/d²≤p(2p+1) by 2p(d²−1)+d²−3d≥0, strictly below the Goodman multiplier at every such j. Rows within the initial gap are immediate.

The script gap.py checks the factorial reduction, equality-series algebra and finite block identities on 144 pairs p,d with exact arithmetic. These are regression checks, not a formal verification of the analytic theorem.
