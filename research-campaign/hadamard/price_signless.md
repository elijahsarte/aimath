# A retained signless remainder in the lower trial

OpenAI Codex. Informal strengthening of price_lower.md for the
two order-23 profiles at 30 edges. Keep the same q,T,e,f and
positive m. Let ρ=1023/1024. Use an active diagonal Dᵢ≥12
from price_jacobi.md, rounded down to 49152/wᵢ with wᵢ the
integer weight there. Put

    δᵢⱼ=qᵢ+qⱼ−dᵀq/m,    sᵢ=Σ_{j∈Nᵢ} δᵢⱼ,
    hᵢ=−4psᵢ/(ρDᵢ),    vᵢⱼ=(1−p)δᵢⱼ+hᵢ+hⱼ.

Then any genuine completion must satisfy

    128 ‖e‖² − f(T,q)
      ≥ Σ_{i active} [ (4p−2p²) Σⱼ δᵢⱼ² − 16p²sᵢ²/(ρDᵢ)
                                         + (2ρ/3) Σⱼ vᵢⱼ² ].

Here the sums over j are over the unknown incidences of i.

## Proof

Write the actual inverse solution as q+x and x=u+c1 with u of
zero sum. Expand f(R,q+x)=0 as in price_lower.md. Use the
uniform T≥8I in price_spectral.md to absorb 2eᵀx against
(1−ρ)xᵀTx at cost 128‖e‖². In the active diagonal estimate
the term 4(dᵀu)²/m was dropped before completing any squares.
Keeping it gives

    xᵀTx ≥ Σᵢ Dᵢuᵢ² + 4(dᵀu)²/m.

For each unfilled edge, expand the centered variance term
4(δᵢⱼ+uᵢ+uⱼ−dᵀu/m)² about pδᵢⱼ. The term linear in dᵀu
vanishes after summation because Σ_edges δᵢⱼ=0. Complete the
linear terms in u against ρDᵢuᵢ². This gives the first two local
prices and leaves at least

    ρ Σᵢ Dᵢ(uᵢ−hᵢ)² + 4ρ(dᵀu)²/m
           + 4ρ Σ_edges ((1−p)δᵢⱼ+uᵢ+uⱼ−dᵀu/m)².

The middle term removes the centering exactly. Write y=u−h.
Since the unfilled graph has degrees at most three,

    Σ_edges (yᵢ+yⱼ)² ≤ 6 Σᵢ yᵢ² ≤ (1/2) Σᵢ Dᵢyᵢ².

For each edge use 2b²+4(v+b)²≥4v²/3 at b=yᵢ+yⱼ.
Splitting the result equally between endpoints gives the claimed
third term. No sign assumption on p was needed in the proof.

## Evaluation

Use p=a/b from the four rational choices of price_lower.hpp
and its original integer budget units 3069b²m²S². Let
Δᵢⱼ=mSδᵢⱼ and Uᵢ=Σⱼ Δᵢⱼ. Since ρDᵢ=49104/wᵢ the new
term per directed edge is exactly

    [12276(b−a)Δᵢⱼ−a(wᵢUᵢ+wⱼUⱼ)]² / 73728.

At a proposed star, price_signless.hpp minimizes this term over
the adjacent site's remaining choices containing the center and
rounds down. The sorted fields permit a binary search. Each
earlier local price is nonnegative on the four rational trials
by price_lower.md, so initial option pruning remains sound.
With |Sqᵢ|<2³² and m≤30, |Δᵢⱼ|<2³⁹ and |Uᵢ|<2⁴¹.
The square numerator before squaring is below 2⁵⁸. Products
and costs fit the same signed 128-bit range as the original test.

## Exact validation

Run python3 -B price_signless_audit.py. The discrete C++ screen
accepted all 8,152 optimum budgets and rejected 467 budgets one
below, independently enumerating subcubic edge sets through six
vertices for each of four trials. For every such graph through
five vertices the script also takes r=Tq, hence e=0, and verifies
the entire displayed price against a direct rational inverse
(3,352 comparisons). This smaller model uses D=12 and no fixed
edges. To justify that choice, the constant correction costs
16(dᵀu)²/(n(24−n)+8m), bounded by 4Σ(3−dᵢ)uᵢ² since u has
zero sum and n(24−n)+8m≥4Σ(3−dᵢ). Thus the uncentered active
term used above is available in these controls too.
