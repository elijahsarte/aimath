# Completing the bivalent degree-nine polynomial rows

**Informal proof with rational interval checks.** Combine these rows with ninth.md. For only one simple zero in the disk, eight exterior reciprocals give the binomial bounds from row six on. In row five use 70 when s≥7/4, and otherwise Newton's bound (s⁴+48s²+192+64s+48)/24 <35.

For the saturated zero pair, retain the notation of ninth.md. Write eₖ for the elementary symmetric functions of the seven exterior reciprocals, so e₁=S, e₂=E, e₃=F, e₄=G. Then 7r+Y≥1 gives rows eight and nine by binomial bounds. For each remaining row use

    aₙ=eₙ₋₂ a₂+r(S eₙ₋₂−eₙ₋₁).

## The fifth row for s≤37/10

Rotate the reciprocals to make S=s real, which preserves the moduli of all homogeneous forms here. By the centered calculation in ninth.md,

    |F|≤3s³/98+7s/2+(1+2s/7)(7−s²/7)/3 = L(s) <20.

Newton gives 8(SF−G)=S⁴−2S²M₂−M₂²+2M₄. Put A=34s⁴/49, B=16s²/7, Z=M₂−s²/7 and T=|Z|≤7−s²/7. Then

    |A−BZ−Z²|² ≤ (A+T²)²(1+B²/(4A))=(A+T²)²·49/17.

For s>0 this follows by completing the square in Re Z, with leading coefficient −4A. At zero use the final bound directly. The upper bound for A+T² is convex in s², so the endpoints suffice to obtain |A−BZ−Z²|<266. Adding 2|M₄|≤14 gives |SF−G|<35.

## The sixth and seventh rows for moderate s

For z on the unit circle put X=2+2s Re z/7, again rotating the reciprocals. By arithmetic-geometric mean |Q(z)|≤X^(7/2). The Fourier coefficients of (s−conj z)Q are s eₖ−eₖ₊₁. Using Cauchy with the factors X² and |s−conj z|X^(3/2) gives

    |s eₖ−eₖ₊₁|² ≤ M₄'[(s²+15)M₃'−7M₄'],

where M₃'=8+12s²/49 and M₄'=16+48s²/49+6s⁴/49² are the circle means of X³ and X⁴. Both factors in the bound have nonnegative coefficients after expansion. The product is below 64² at s=19/5, and below 105² at s=9/2. Since |e₄|≤35 and |e₅|≤21, these cover rows six and seven up to their respective cutoffs.

## Remaining parameter boxes

All violations therefore require s>37/10. In the respective rows one also needs

    20Y<min(35,L(s)),   43r+35Y<35,   98r+56Y<21

from the direct binomial bounds in aₙ=eₙ₋₂−r eₙ₋₁. Each implies r<13/20 by Y≥rs−1. For the fifth row use L(s) up to s=17/4 and 35 beyond.

To exclude the remaining boxes combine the joint disk of ninth.md with a relation between projected moments. With S=s exp(iθ), write yᵢ=xᵢ exp(−iθ), bᵢ=Re yᵢ, m=s/7. Put

    U=Re(exp(−2iθ)M₂)−2s²/7+7=2Σ(bᵢ−m)²+Σ(1−|yᵢ|²)≥0.

Since Re(yᵢ³)=4bᵢ³−3bᵢ+3bᵢ(1−|yᵢ|²), centering the cubes gives

    Re(exp(−3iθ)M₃)≤4s³/49−3s+(2+4s/7)U,

where 2+4s/7≥3 on the interval in question. Define X₂=h₂−λV and X₃=h₃−μ(h₂+rV). Then Re(exp(−2iθ)X₂)=h+U/4 with h the left side of the projection inequality in ninth.md. Expanding the series yields

    h₃=−S³/48−S M₂/8−M₃/6+(r/2)h₂−r² S/16+r³/8.

Write P=11s/8−s³(1/48+1/28+2/147). For any A≥4(s/8+(2+4s/7)/6), the real projection of the first three terms onto exp(3iθ) is at least P−AU/4. Use the upper endpoint of s on each box for A. Substituting U/4=Re(exp(−2iθ)X₂)−h, then applying the joint disk and Cauchy, gives the necessary inequality

    P+A h ≤ (Bλ+μr)|V|+r²s/16+r³/8+D√(γ+(A+B)²),

where B=|r/2−μ|. In the checker μ≥r/4 is used for its enclosure. This additional restriction excludes the cases where the h₂ projection alone loses too much by allowing arbitrary third moments.

Replay python3 -B research-campaign/goldman/upper_ninth.py. Rational subdivision gives 154, 100 and 18 leaves for the three rows. This completes the informal degree-nine bivalent polynomial proof, without a new Lean certification or a claim about unrestricted analytic functions.
