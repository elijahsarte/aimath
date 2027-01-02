# The second excess row for arbitrary univalent polynomial lifts

**Informal theorem with a finite exact certificate.** Let φ be analytic and
univalent on the disk, φ(0)=0 and φ′(0)=1. Let F=P(φ)=Σ bₖ zᵏ for a
complex polynomial P of degree at most p, p≥1. Then at n=p+2,

    |bₙ| ≤ Σ_{j=1}^p D(p,p−j,2) |bⱼ|,

where D is Goodman's multiplier in lifting.py. This needs neither real
coefficients nor lower-parameter hypotheses. A rotated Koebe function
attains the bound in each column. The argument also recovers n=p+1.
It does not treat general p-valent functions.

## Ordered jumps in the inverse

Put u=φ⁻¹ near zero. The polynomial giving input column j is the
truncation through degree p of u(X)ʲ, since composing with φ gives
zʲ through order p. These columns and the constant span all P. Write
aₛ=[X^{j+s}]uʲ and d=n−j. Since [z²]φ=−u₂, the n=p+2 column equals

    (n−1)u₂ a_{d−1} − a_d.                                      (1)

For the dense class of single-slit maps, use the classical
[Loewner representation, equations (4) and (5)](https://arxiv.org/pdf/nlin/0412016#page=4).
In our convention φ=lim eᵗ gₜ with g₀=z and

    ∂ₜgₜ=−gₜ (1+κ(t)gₜ)/(1−κ(t)gₜ),    |κ(t)|=1.

It suffices to work with this class by continuity of finitely many
coefficients under locally uniform convergence. For the local inverse
vₜ of gₜ, differentiation gives
∂ₜ(vₜʲ)=z ∂_z(vₜʲ)(1+κ(t)z)/(1−κ(t)z). Thus the coefficients
aₛ(t)=e^{−(j+s)t}[z^{j+s}]vₜʲ have a₀(t)=1 and for s>0,

    aₛ(0)=0,    aₛ′(t)=Σ_{0≤h<s} 2(j+h) e^{−(s−h)t} κ(t)^{s−h} aₕ(t).

They tend to aₛ by formal inversion. Write f(x)=κ(−log x). Iterating the
integrals gives one term per composition of s with jumps bᵢ>0 and cuts
0=r₀<r₁<⋯<rₗ=s, bᵢ=rᵢ−r_{i−1}. The integrand on 1>x₁>⋯>xₗ>0 is

    Z ∏ᵢ 2(j+r_{i−1}) xᵢ^{bᵢ−1},     Z=∏ᵢ f(xᵢ)^{bᵢ}.

In particular u₂=2μ with μ=∫₀¹f. Integrating without Z starting from
the last variable gives the mass

    w = ∏_{h in {r₀,…,r_{l−1}}} 2(j+h)/(s−h).

Summing these weights, or using Lagrange inversion for the constant
driver f=1 and its inverse U=X(1+U)², gives

    Vₛ = j/(j+s) binom(2j+2s,s).

Consequently the internal cuts 1≤r<s are independent under w/Vₛ,
with probabilities 2(j+r)/(2j+s+r). The mass of (1) at constant
driver is 2(n−1)V_{d−1}−V_d=D(p,p−j,2) by the factorial formula.
For n=p+1 the column is simply −a_{p+1−j}, bounded by V_{p+1−j}
which equals D(p,p−j,1).

## Inserting a singleton

Expand the product in (1) by interleaving the independent variable from
u₂ among the ordered variables in a_{d−1}. The resulting paths of size d
have a marked singleton jump bᵢ=1. Compared with the a_d density on the
same path, the ratio including the factor n−1 is

    (n−1)/(j+r_{i−1}) ∏_{i≤k<l} (j+rₖ−1)/(j+rₖ) ≥ 1.

Indeed inserting all skipped integers from r_{i−1}+1 to d−1 can only
decrease the product, and gives equality by telescoping. Thus every
path having at least one singleton has nonnegative net weight. Write
(1) as H−N, where N consists of the original paths with no singleton,
and H is the remaining positive measure integrated against Z.

Let Aₛ be the mass of size s paths without a singleton (A₁=0), and put
A=A_d and M=2(n−1)V_{d−1}−V_d+A. These are the masses for N and H.
We must show |H−N|≤M−A. Rotate the driver so μ∈[0,1], which rotates all
terms by the same phase. Put η=1−μ.

For each fixed path of size d under its normalized density,

    E|Z−1|² ≤ 2d η Σ bᵢ² ≤ 2d³η.                               (2)

To see this, take d independent uniforms grouped into blocks of sizes bᵢ.
The block maxima have densities bᵢ x^{bᵢ−1}. Condition on their strictly
decreasing order. This event depends only on the permutation of ranks,
so it preserves the joint law of the sorted sample. By telescoping and
Cauchy, |Z−1|² ≤ (Σ bᵢ²) Σᵢ |f(xᵢ)−1|². Bound the last sum by the
corresponding sum over all d uniforms, whose expectation remains 2dη.
All marked and unmarked copies of a given path have the same normalized
density.

## A large-degree test

On paths with at least two singletons, at least half of the product
density in (1) remains after subtraction. This half is exactly the
interleaving of u₂ with lower paths having a singleton, scaled by
(n−1)/2. It has mass B=(n−1)(V_{d−1}−A_{d−1}) and absolute value at
most μB. Hence |H|≤M−Bη. For independent samples Z,Y from the positive
and negative parts, (2) gives E|Z−Y|²≤8d³η. In particular

    2(MA−Re(H conjugate(N))) ≤ 8d³η MA,
    M²−|H|² ≥ MBη,      A²−|N|² ≥ 0.

Expanding the square gives the claim provided B≥8d³A.

Write qₛ=Aₛ/Vₛ. No singletons means that cuts 1 and s−1 are absent
and no two consecutive cuts occur. Hence qₛ decreases weakly with j.
For s≥2, Aₛ/V_{s−1} also decreases, since removing the forced absence
of cut s−1 leaves a decreasing event and

    Vₛ/V_{s−1} · 1/(2j+2s−1) = 2(j+s−1)/(s(2j+s))

is nonincreasing in j. Since n−1≥d, it therefore suffices at j=1 that

    8d² A_d/V_{d−1} ≤ 1−q_{d−1}.                              (3)

For 14≤d<200 singleton_paths.py verifies (3) exactly, carrying the
probabilities of still valid cut sets with the last cut absent or
present. The largest left/right ratio is 27304570800/35193781147.
For d≥200, pair disjoint consecutive positions from ceil(s/2) through
s−1. Each cut has probability at least 2/3 there, so
qₛ≤(5/9)^floor(s/4). At j=1 the V ratio is at most four. Thus the left
side of (3) is below 1/2 and the right above 1/2. Indeed
32(4r+3)²(5/9)^r<1/2 at r=50 and decreases thereafter.

## A small-degree test

The all-singleton path has net weight C=(d−1)2ᵈ binom(j+d−1,d),
since each of d markings has ratio one. Its integral is Cμᵈ by symmetry.
Set T=Σ w Σ bᵢ² over paths of size d without singletons. By (2),

    A−Re N ≤ dηT.

We claim C≥2A+T suffices. Put t=μᵈ. The geometric sum and AM-GM give
2tdη ≤ (1+t)(1−t), since 2t/(1+t)≤√t≤(1+μ+⋯+μ^{d−1})/d. Therefore

    2(A−t Re N) ≤ 2A(1−t)+2tdηT ≤ C(1−t²).

Expanding and using |N|≤A gives |Ct−N|≤C−A, and the triangle inequality
for the other positive paths finishes. Every path weight divided by
the all-singleton weight is a product of (d−h)/(2(j+h)) over missing
cuts h, hence decreases with j. For 3≤d≤13 the script verifies
(2A+T)/C≤1 at j=1, and for d=2 it verifies the same test at j=2.

Finally d=2, j=1 is the third coefficient of φ. Here (1) is
4μ²−2∫₀¹x f(x)² dx. Rotate the driver to make this number real
nonnegative, dropping the earlier normalization of μ. Put g=Re f.
The real part is bounded by 1+4[(∫g)²−∫x g²]. Now
(∫g)²=2∫_{0<y<x<1}g(x)g(y) dx dy ≤ ∫x g²+1/2 by
2g(x)g(y)≤g(x)²+1. This gives the required bound three.

Run python3 -B -X utf8 research-campaign/goldman/singleton_paths.py.
Alongside both finite tests this checks the interleaving densities,
mass identities and moments on 8,184 paths. No Lean claim.
