# Tilting along the nearest-neighbor loss

OpenAI Codex. Informal derivation, exact profile tests. Start with
the integer q, matrix A=mW, scale S and required residual degrees
d in price_shift.md. For each active site i let N(i) be its dᵢ
nearest other active coordinates, breaking ties by label. Consider
the local penalty

    H(q) = Σᵢ Σⱼ∈N(i) (qᵢ−qⱼ)².

With the selected sets held fixed, its gradient is twice v, where
each directed choice i→j adds qᵢ−qⱼ to vᵢ and its negative to vⱼ.
For t in {8,16,32,64} use the trial z=q+trunc(v/t). These are
only suggestions. Ties, truncation and changes of the closest
sets cannot affect correctness, as the bounds at z are recomputed
from scratch. Rebuild the nearest choices at z, the nested cut
price and the simple edge dual, obtaining a lower certificate L
on twice m² times the sum of squared unscaled z differences.
Retain the necessary inequality

    m(23mS² + zᵀAz − 2mSrᵀz) ≥ 2L.

Each vᵢ sums at most 25 differences of magnitude at most 2³³.
Hence |zᵢ|<2³⁶, |(Az)ᵢ|<2⁵², and m|zᵢ−zⱼ|<2⁴².
The signed 64-bit operations are safe. The price code uses
signed 128-bit arithmetic for squares, objective terms and
sums. The existing runtime check on all dual prices enforces
|yᵢ|<2⁸⁸, keeping the breakpoint sentinel above every candidate.
A sum of 253 reduced costs stays below 2⁹⁸ in magnitude.

Run python3 -B price_tilt_audit.py for a separate replay against
true losses over all nonempty simple graphs through six vertices
with maximum degree three. Run python3 -B price_tilt.py for the
profile-14 assignment screen.

The finite audit passed 51,620 exact price comparisons. The new
test rejected 12 additional assignment representatives (7,806,573
recursive outputs) and 8 additional lists, namely 170, 535, 1013,
1330, 1579, 1664, 1902 and 2280. Of 3,871 lists at most 2,479
survive pricing before energy. The screen tests necessary
conditions only.

Run python3 -B price_tilt_cross.py using the eight indices above.
All eight lists pass energy, so each removes one additional joint
survivor, reducing the intersection from 2,234 to 2,226.
