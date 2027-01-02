# Uniform area estimate with an inverse valence gain

OpenAI Codex. Informal analytic lemma for the localized regime of
star_budget.md. Write g for the analytic factor there, reserving
H=1+d for the defect budget. Assume the strictly dilated p-valent
setting and all p zeros located, with at most d displaced roots of
moduli rⱼ≤C H²/p. Write n=2p and

    F=z^p B g^(-n),   B=∏(1−αⱼ/z)(1−conj(αⱼ)z),
    g(0)=1,   g′(0)=−s≤0,   P=1−z,   W=g−P,
    E=Σ(2j−1)|Wⱼ|²,   e=1−s,   η=|e|+E.

Sums in E start at j=1. The analytic g is zero-free past the
closed disk. Write D(x) for the even part of B as a polynomial
in x=2−z−1/z on the circle. Let κ dominate the C² norm of D−1
on [0,20] and the C¹ norm of the disk extension of the odd part,
with θ≤κ dominating the latter norm. One may take

    κ=C H²/p,     θ=C H Y/p,

increasing the constant for κ if necessary. Indeed for j≥1,
|B₋ⱼ|≤C H(d/n)^j, |Im B₋ⱼ|≤Y(d/n)^j and B₀−1=O(H⁶/p²)
by star_budget.md. The polynomials z^j+z^(−j) have coefficient
absolute sum weighted by 20^l at degree l at most 2·24^j by
the recurrence in tilted_cluster.md. Two derivatives add at
most a factor j². The odd part extends by
i Σ Im Bⱼ (z^j−conj(z)^j) on the disk, with gradient cost
at most 2 Σ j |Im Bⱼ|. Geometric summation gives both bounds,
also for any fixed finite list of analogous norms on fixed
closed annuli with adjusted constants.

## Bounds independent of the initial energy

Let J=g / ∏(1−conj(αⱼ) z)^(1/p), using powers normalized at
zero. Then F is a Blaschke product divided by J^n. The Blaschke
angular speed divided by p is ≤1+ε, where ε=3Σrⱼ/p=o(1).
As in tilted_zero.md, each decreasing radial weight tending to
zero at infinity has nonnegative integral against d arg F along
the circle. Indeed subtract the image curve from p large positive
circles. Winding off the curves is nonnegative and vanishes near
zero by the argument principle. Green's formula and passage to
infinity give the claim for the piecewise smooth weights used
here. In particular using |F|^(−1/p) gives

    2 Σ j|Jⱼ|² ≤ (1+ε) Σ |Jⱼ|²,

where the right sum includes J₀=1. Hence Σ j|Jⱼ|²≤1+o(1).
On |z|=1/2 Cauchy gives |J|<2. There the Blaschke product
has modulus ≥2^(−p)∏(1−2rⱼ)/(1+rⱼ/2)≥(.45)^p eventually.
Thus |F|>10^(−p) there. By Rouché, every value of smaller
modulus already has p preimages inside counting multiplicities.
Consequently |F|≥10^(−p) on the outer annulus by valence,
giving |J|≤√10 there and throughout. The multiplier from J to
g tends to 1 in C¹ by summing logarithms. Hence |g|≤4 and
E=O(1) by the disk L² norm of g′. Use normalized measures
dt/(2π) on the circle and dx dy/π on the disk.

## Logarithmic calibration

For real ψ with ψ(0)=0, 1/2≤ψ′≤3/2 and |ψ″|,|ψ‴|≤2 on
[0,20], put q=|g|² and

    Qψ(g)=∫boundary (ψ(q)/q) Qg,   Qg=q−2 Re(zg′ conj(g)).

Then uniformly in the test and in p,

    Qψ(g) ≥ −C(κ E+θ√E)/p.                                      (1)

Extend D constantly and ψ linearly above 20. The relation
t=D(y)/y^p determines a decreasing y(t) since 20 sup |D′|<p inf D.
Apply the area inequality with weight ψ(y(t)). On the circle,
|F|=B/q^p and d arg F=p Qg dt/q where dt is angular measure
before normalization. Thus the area inequality uses ψ(q k) in
place of ψ(q), with b k^p=D(q k) and b=B there.

Extend b=D(x)+odd to the disk, now x=|P|². Write h=p log k and
f=log D. For |h|≤1 and 0≤q≤16, q exp(h/p)<20 eventually.
The map h↦ f(q exp(h/p))−log b maps [−1,1] into itself and
has derivative of absolute value ≤Cκ/p<1/2. At h=0 its value
is bounded by C(κ|W|+θ). Thus

    |h|≤C(κ|W|+θ),    |∇h|≤C(κ(|W|+|W′|)+θ).

For the gradient, after moving its implicit term to the left,
the right side is k f′(qk)∇q−∇log b. Subtract f′(x)∇x from
both terms. Use |q−x|≤6|W|, |∇(q−x)|≤8|W′|+2|W|, the C²
bound on f and the C¹ bound on b−D(x). The coefficient of
∇h is at least 1/2. This retains the factor 1/p on passing
from h to k−1 and ∇k.

In particular the multiplier error

    T=(k−1) ∫₀¹ ψ′(q(1+t(k−1))) dt

satisfies |T|≤C(κ|W|+θ)/p and
|∇T|≤C(κ(|W|+|W′|)+θ)/p. Here θ≤κ and |W|≤6 control
products with |W′|. Thus the disk gradient norm of T conj(g)
is at most C(κ√E+θ)/p. Since QP vanishes pointwise on the
circle, Qg+2 Re(zW′ conj(g))=O(|W|) there. Cauchy–Green gives

    ∫boundary z W′ U = ∫disk W′ ∂̅U

for smooth U. Apply with U=T conj(g) and use Cauchy–Schwarz.
The boundary and disk L² norms of W and the disk norm of W′
are at most √E by Parseval. This bounds the integrated error
by C(κE+θ√E)/p, proving (1).

## Consequences for the real modes

Taking ψ(x)=x gives Qψ(g)=2e−E. Absorption and the elementary
product inequality now give

    e≥cη−C θ²/p².                                               (2)

Indeed 2e≥E/2−Cθ²/p² for large p. For e≥0 include e on both
sides with a smaller absolute c, and for e<0 the same inequality
bounds |e|+E by Cθ²/p².

For j≥1 let fⱼ(x)/x have even Fourier coefficients wₗ satisfying
wₗ=0 for l≥j and 2(l wₗ₋₁−(l−1)wₗ)=1_{l=j} for l≥1.
Then |wₗ|≤1 and the same coefficient recurrence gives C³ norm
of fⱼ on [0,20] bounded by C^j. Thus ψ=x±C₀^(−j) fⱼ is
admissible for a sufficiently large absolute C₀. Its variation
at P in direction W is 2 Re W₁±C₀^(−j) Re Wⱼ, by QP=0
and the Fourier coefficients as in star_clusters.md. The
remainder is O(E) uniformly. Indeed Cauchy–Green applied to
g′ ψ(q)/g gives

    Qψ(g)=∫boundary ψ(q)−2∫disk ψ′(q)|g′|².

Taylor expansion against |P′|² costs O(|W|²), the mixed term
costs O(|W||W′|), and the quadratic derivative term costs
O(|W′|²). The boundary remainder costs O(|W|²). Thus

    |Re Wⱼ| ≤ C₁^j (η+θ²/p²).

On a fixed small disk the linear term of −2 log(g/P) therefore
has real coefficients bounded by C₂^j(η+θ²/p²), while its
imaginary coefficients cost C₂^j√E. The higher-order remainder
is O(E) by the local uniform estimate |W|≤C|z|√E. Its first
mode is zero, and the first mode of −2 log(g/P) is −2e.
This supplies the uniform local energy input in star_budget_end.md.
No annulus propagation or coefficient comparison is claimed by
this lemma alone.

Run python3 -B star_uniform_energy.py for exact polynomial,
trace, variation and derivative majorant checks. These finite
identities do not certify the analytic argument in Lean.
