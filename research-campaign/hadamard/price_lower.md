# A centered dual for the lower Gram matrix

OpenAI Codex. Informal inequality under the assumptions of price30.md.
Let T be the lower matrix after fixing all exceptional incidences and
m the number of unknown edges. Every vertex with dᵢ>0 is ordinary, of
original degree aᵢ=3. For a trial q put

    e=Tq−r,   δᵢⱼ=qᵢ+qⱼ−dᵀq/m,   sᵢ=Σ_{j in Nᵢ} δᵢⱼ.

Here Nᵢ denotes the unknown neighbors. For any real p a sign
realization requires

    Σᵢ [(4p−2p²) Σ_{j in Nᵢ} δᵢⱼ² − (4096/3069)p² sᵢ²]
      ≤ 256 ‖e‖² − f(T,q).

The negative square gives the largest discount for incident edges
having similar δ. This improves the uniform lower price when the
degree is below three or some incident entries differ substantially.

## Derivation

Write h=u+c1 with u perpendicular to 1. The matrix before fixing
edges is M=24I−J−4 diag(a)+4aaᵀ/30. Since T≥M by conditioned_gram.md,

    hᵀTh ≥ Σᵢ (24−4aᵢ) uᵢ² + 4(aᵀu)²/30 + 8c aᵀu + 263 c²
         ≥ 12 Σ_{dᵢ>0} uᵢ².

The second inequality completes the square since 4/30≥16/263.
Using T≥4I from price30.md, reserve 1/1024 of hᵀTh to absorb
2eᵀh with loss at most 256 ‖e‖². In the expansion

    f(R,q+h) = f(T,q) + 2eᵀh + hᵀTh
               + 4 Σ_edges (δᵢⱼ+uᵢ+uⱼ−dᵀu/m)²

bound each final square x² from below by 2pδᵢⱼ x−p²δᵢⱼ².
The centered term drops out because the edge sum of δ is zero.
The linear term in u is 8p Σᵢ sᵢuᵢ. Complete the square separately
against (1023/1024)12 uᵢ² at every active site. This loses at most
(4096/3069)p² sᵢ² there. Take q+h=R⁻¹r so that the left side
vanishes. This proves the necessary inequality.

## Exact tests

For p=a/b use (a,b)=(1,3),(2,5),(1,2),(3,5). All local prices
are nonnegative by sᵢ²≤3 Σ δᵢⱼ². Scale by 3069 b² m² S² where
S=2²⁸ and q=z/S. Apply the reciprocal incidence deletions from
price_star.md to each budget separately. The bounds in price30.md
give residual norm squared below 2¹⁰³ before multiplying by 256.
Since 3069 b²<2¹⁷, the budget needs a tighter bound for the signed
128-bit test. In fact each entry
of mT has absolute value at most 30(24+12)+36=1116, so a scaled
residual coordinate has absolute value below 23·1116·2³²+30·7·2²⁸
which is below 2⁴⁷. This bounds the error sum below 2⁹⁹ and the
scaled budget magnitude below 2¹²⁵. Each scaled δ before squaring is below 2⁴⁰, so sums of
local prices also fit. Only trial generation uses floating point.

Run python3 -B price_lower_audit.py for the exact rational comparison
with direct least squares on small graphs. Run python3 -B price_lower.py
for the complete profile 14 price chain. No Lean claim.

The rational audit checks 838 nonempty labeled subcubic graphs through
order five. The best tested price beats the uniform 4/3 times the
edge square sum in 818 instances. On profile 14 the price chain
eliminates 32 additional representatives across 22 entire lists,
leaving 4,284 representatives, 2,432 lists and 31,539,452,920
recursive outputs. See price_lower_cross.py for the energy overlap.

The energy replay passes 18 of the 22 newly removed lists. Only
739, 2337, 3226 and 3282 were already excluded by energy. The
combined profile 14 upper bound therefore falls to 2,183.
