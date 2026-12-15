# Long ranges of analytic Goodman rows from a single vanishing coefficient

**Informal proof with exact endpoint certificates.** Let f be analytic on the unit disk and at most p-valent. Suppose its first nonzero term is bₚ zᵖ and bₚ₊₁=0. Then the Goodman rows at n=p+j hold strictly throughout the following ranges. No bound on the degree is required.

| Valence | Covered positive offsets j |
|---|---|
| p=2 | j≤56 |
| p≥3 | j≤100p |
| p≥4 | j≤150p |
| p≥5 | j≤290p |
| p≥6 | j≤650p |
| p≥8 | j≤1200p |
| p≥10 | j≤1800p |
| p≥12 | j≤2400p |
| p≥15 | j≤3200p |
| p≥20 | j≤4300p |
| p≥30 | j≤6200p |
| p≥50 | j≤7500p |
| p≥100 | j≤10000p |

In this setting the majorant divided by |bₚ| is D(p,j)=binom(2p+j−1,j). Use the analytic notation of gap.md with d=2. For 0<λ<4 and |z|=r, Cauchy applied to the weighted area norm gives

    |H(z)−1|² ≤ L² = Σ_{i≥2} λ r^{2i}/(2i−λ).

If L<1 then |A(z)|=|H(z)|^{−2p/λ}≤Eᵖ, with E=(1−L)^{−2/λ}. Cauchy's coefficient estimate therefore gives the desired strict inequality whenever

    rʲ D(p,j) > Eᵖ.                                             (1)

## Short offsets

Rows one and two in offset notation already follow strictly from gap.md. Suppose 3≤j≤p. Set λ=2 and r²=j/(4p)≤1/4. Then L≤r²/√(1−r²)≤6r²/5, so

    (1−L)ᵖ ≥ (1−3j/(10p))ᵖ ≥ (7/10)ʲ

by concavity of log. Thus |cⱼ|≤[(20/7)√(p/j)]ʲ. Since j!≤jʲ/2^{j−1} by induction using (1+1/j)ʲ≥2, D(p,j)≥(4p/j)ʲ/2. The ratio is at most 2(5/7)ʲ<1.

## Lifting finitely many endpoint comparisons

For fixed p,r the sequence rʲD(p,j) is log-concave in j by the ratio r(2p+j)/(j+1). Thus it suffices to check the endpoints of any one interval using the same r,λ. Moreover for fixed r,λ condition (1) is closed under addition of pairs (p,j), since

    D(p+q,j+k)≥D(p,j)D(q,k).

Indeed (1−z)^{-2(p+q)} is the product of the two series with exponents −2p and −2q and all coefficients are nonnegative.

Given positive integers P,a,b with a<b, suppose (1) holds at both offsets ap,bp for P≤p<2P. Then it holds for all p≥P and ap≤j≤bp. Split p into summands from [P,2P−1] by repeatedly taking off P until the remainder lies there. The integer intervals [apᵢ,bpᵢ] sum to the entire interval [ap,bp], so the two previous observations apply. Different such ranges may use different radii and area parameters.

## Exact arithmetic

Run python3 -B research-campaign/goldman/cones.py. Four intervals cover p=2 from j=3 on. Seventeen additional ranges with nondecreasing starting valences use 572 exact endpoint comparisons. Each successive range starts at the previous upper slope. For r=a/b and λ=c/d, the script rounds each r^{2i} and its contribution to L² upwards with denominator 10¹⁸. After N=ceil(10/(1−r)) terms the remainder uses the first omitted denominator and the geometric series. Integer square roots round L upwards. Integer bisection then rounds E upwards by testing the equivalent inequality Eᶜ(1−L)^{2d}≥1. For rʲ the repeated squarings and products round downwards before the final integer comparison. The script verifies the arithmetic of the cover. The area argument and lifting proof have not been formalized in Lean.
