# A one-step lift between Goodman inequalities of consecutive valences

**Informal theorem.** Let p≥2, f analytic on the disk and |u|,|v|≤1.
Define an analytic g by removing the singularity at zero in

    g(z)=(1−uz)(1−vz) [f(z)−f(0)]/z.

If g satisfies the Goodman inequalities at parameter p−1, then
f satisfies them at parameter p. This is a statement about the
coefficient inequalities themselves. It does not assume either
function is of finite valence.

The lift is also valid if g is a finite or absolutely locally
uniform sum of functions satisfying the lower inequalities,
provided in each of the first p−1 positive degrees their
coefficients have a common phase. This follows by adding the
inequalities. The phase may depend on the degree.

## Recurrence for the multipliers

Write Dₚ(j,k) for the multiplier of b_{p−k} at n=p+j.
It is zero outside 0≤k<p. For every j≥1,

    Dₚ(j,k)= [k=0](j+1) + [k=1]j
      + Σ_{a=1}^j (j−a+1) [D_{p−1}(a,k)
                    + 2D_{p−1}(a,k−1) + D_{p−1}(a,k−2)].

Indeed evaluate the recurrence in reciprocal.md at all parameters
one. The kth coefficient of the multiplying series in y is
1,2,1 for k=0,1,2 respectively, times (1−x)^{-2}. The old
column p−1 vanishes, so no undesired term is used. The two
inhomogeneous terms are hⱼ=j+1 and h_{j−1}=j. Evaluation at one
was proved by elementary polynomial interpolation. No coefficient
inequality for general functions is used in this identity.

## Lifting

Write σ=u+v, τ=uv, cₙ=[zⁿ]g, bₙ=[zⁿ](f−f(0)). Then b₀=0 and
cₙ=b_{n+1}−σ bₙ+τ b_{n−1} for n≥1. Put
hᵣ=Σ_{i=0}^r uⁱ v^{r−i}, so |hᵣ|≤r+1. Iterating the recurrence,

    bₚ₊ⱼ = hⱼ bₚ − τ h_{j−1} b_{p−1}
            + Σ_{a=1}^j h_{j−a} c_{p−1+a}.

Apply the lower Goodman inequalities to c_{p−1+a} and then use

    |c_{p−1−k}| ≤ |b_{p−k}| + 2|b_{p−1−k}| + |b_{p−2−k}|

for 0≤k≤p−2. The preceding identity for Dₚ gives exactly the
required upper bound, with no loss of constants.

## Iteration with independent factors

If an analytic g satisfies |[zⁿ]g|≤n|[z]g| for n≥2, then
replacing it successively by

    c + z g(z)/[(1−uz)(1−vz)]

preserves all rows at the next parameter. The constants and pairs
can vary at each step. Starting with a constant at parameter zero
also works, since the first step gives the coefficients hᵣ.
Consequently, for any independent pairs |uᵢ|,|vᵢ|≤1, every
linear combination of 1 and the p functions

    zᵈ / ∏_{i=1}^d [(1−uᵢz)(1−vᵢz)]      (1≤d≤p)

satisfies all rows. The common-product constraint uᵢvᵢ=τ from
reciprocal.md is unnecessary here. The proof extends to iterating
from any nonrational analytic input satisfying the lower rows.

A sufficient route to the full problem would be to show that
for every at most p-valent f one can choose a pair producing a
constant or an at most (p−1)-valent g. The lift would then
combine with the univalent coefficient theorem by induction.
No such valence reduction is asserted here. The weaker condition
that g satisfy the lower coefficient inequalities is enough.

Run python3 -B research-campaign/goldman/lifting.py. The script
checks 65,520 exact second differences of the multiplier identity,
using initial values Dₚ(0,k)=[k=0] and Dₚ(−1,k)=−[k=1].
It separately builds a varying-product basis by successive lifts
and checks 10,500 coefficient entries after triangular inversion.
These checks and the informal proof have no Lean certification.
