# A sharp spectral floor and its degree-sensitive strengthening

OpenAI Codex. Informal theorem for binary Gram matrices. Write
R=(n+1)I−J+4A, where A is a simple graph on n vertices with
degrees a, maximum degree at most Δ>0, and M>0 edges. Put

    T₀=(n+1)I−J−4 diag(a)+4aaᵀ/M.

As in conditioned_gram.md, T₀≤T≤R for every matrix T obtained
by conditioning the signless edge variance on any subset of
fixed edges.

## A uniform floor at high edge counts

If M≥Δ(n−4Δ), then T₀≥(n+1−4Δ)I. Indeed decompose

    Δ Σ xᵢ = Σ(Δ−aᵢ)xᵢ + aᵀx.

Weighted Cauchy gives

    (Δ Σxᵢ)² ≤ (nΔ−M) ( Σ(Δ−aᵢ)xᵢ² + (aᵀx)²/M ).

The prefactor is at most 4Δ², proving the assertion. Thus for
n=23, Δ=4, M≥28 the full matrix has spectral floor 8, including
the constant direction. For M>28 equality requires support on
vertices of degree four and zero degree moment. In R it also
requires xᵢ+xⱼ=0 on every edge since the signless variance
must vanish. Nonzero equality is then equivalent to having a
bipartite four-regular component. This is sharp at M=29 or 30
by adjoining a path and isolates to K₄,₄. The same witness
gives equality at M=28.

## The two 30-edge profiles

For profiles 9 and 14 after fixing all edges incident to vertices
of degree four, **T>(939/100)I**. This raises the 4I bound used
in price30.md and applies after each further conditioning step.
It does not depend on graphical feasibility of the unfilled part.

Let F be the fixed adjacency, d the remaining demands, m half
their sum and

    H=F−diag(d)+ddᵀ/m,    T=24I−J+4H.

Omit the last term of H for m=0. Then H1=a. Give degree-four
vertices weight t=663/500 and all others weight one. By the
edge square inequality and dropping the positive rank-one term,

    yᵀHy ≥ −Σ cᵢyᵢ²,
    cᵢ ≥ dᵢ + Σ_{j fixed neighbor of i} tⱼ/tᵢ.

Both profiles have two degree-four vertices. None has remaining
demand. Thus valid c at degrees 0,1,2,3,4 respectively are
0,t,2t,1+2t,1+3/t, using simplicity for the degree-three and
degree-four rows. Write z=a+c and Z=Σzᵢ. Apply the inequality
to y=x−s1 and optimize the scalar s at zᵀx/Z. It gives

    xᵀHx ≥ −Σ cᵢ xᵢ² + (zᵀx)²/Z.

To show strict positivity after subtracting λI from T use
Dᵢ=24−λ−4cᵢ and α=1879/12500. Weighted Cauchy on the identity
Σxᵢ=Σ(1−αzᵢ)xᵢ+α zᵀx costs

    (Σxᵢ)² ≤ ( Σ (1−αzᵢ)²/Dᵢ + α² Z/4 )
               ( Σ Dᵢxᵢ² + 4(zᵀx)²/Z ).

At λ=939/100 the smallest D is 1/500. The first factor is
less than 1−68/10⁶ for both profiles, checked directly over
the degree counts. Thus T−λI is positive definite.

Run python3 -B price_spectral.py. The code reads both profiles
from the replay inputs, checks both degree encodings, verifies
the rational margins and constructs the three sharp examples.
The inequalities are informal. No Lean or new list count.

## Profile-specific refinement

Set λ to 9.391 for profile 9 and 9.408 for profile 14. Take
t=(20−λ)/8−10⁻⁶ and α=1/(4+2t). This cancels the degree-three
numerator exactly while keeping D₃=8·10⁻⁶ positive. The exact
surpluses exceed 8 and 86 parts per million respectively.
Consequently for an approximate solution v to Tu=b the error
in bᵀT⁻¹b above 2bᵀv−vᵀTv is bounded by ‖b−Tv‖²/λ, by completing
the square. The same certificate works after further conditioning.
