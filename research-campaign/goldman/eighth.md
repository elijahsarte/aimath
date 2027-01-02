# Goodman's bivalent polynomial rows through degree eight

**Informal proof using the signed area argument of area.md.** Use the same perturbation, scaling, rotation and notation throughout. In the case of only one simple zero in the disk, P/(a₁z) has seven exterior factors after padding. With s the magnitude of their reciprocal sum, the third ratio |a₃/a₁| is at most (s²+7)/2 ≤ 5+4s by convexity on [0,7]. For the fourth ratio use (s³+21s+14)/6 when s≤2 and the binomial bound 35 when s≥2. From row five on, binom(7,n−1) suffices by itself.

Now assume P=z(z−r)Q with six exterior factors in Q, padded if necessary. Denote the elementary symmetric functions by S,E,F,G,J,K, their power sums by Mⱼ, and put s=|S|, Y=|1−rS|. All the coefficients are in this normalization. Since 6r+Y≥1, rows seven and eight follow from |aₙ|≤binom(6,n−2)+binom(6,n−1). Higher coefficients vanish. The disk (2) of area.md holds also here, provided r≤18/25. The denominators in the tail recursion are still positive at this larger upper endpoint, as checked in eighth.py. The projection estimate (5) uses the new first two terms 5s²/24−3/2 since the sum of six squares of real projections is at least s²/6.

## Third and fourth rows

Now |Mⱼ|≤6, |E|≤B=3+s²/3 by the centered energy calculation, and |F|≤20. Substituting these changes in the argument of area.md, a third-row violation needs

    r(s²−4)>2(4−s)Y,         s+4>r(2+4s−s²/3),

and a fourth-row violation needs

    r(s³+6−48)>3(10−B)Y,    13+s²/3>r(10s−4).

They imply respectively s>2 and s³>42. In the latter case B<10 whenever s³≤42. The second inequality in each pair implies r<18/25 by concavity of the difference at this radius on [2,6] and [3,6] respectively. The direct bound (6) for the third row is unchanged.

## Fifth and sixth rows

The Newton identities yield the cancellation

    8(SF−G)=S⁴−2S²M₂−M₂²+2M₄.

Write M₂=S²/6+Z, with |Z|≤6−s²/6 by centered energy. The triangle inequality gives

    8|SF−G| ≤ 23s⁴/36 + (7/3)s²(6−s²/6) + (6−s²/6)² + 12
             = 5s⁴/18 + 12s² + 48.

For s≤19/5 this yields |SF−G|<35, so a₅=F a₂+r(SF−G) cannot violate its row. For s>19/5 a violation requires

    35r+20Y < |F−rG| ≤ 20+15r,

hence r+Y<1 and r(s+1)<2. In particular r<18/25.

Since |G|≤15 and |J|≤6, a₆=G a₂+r(SG−J) cannot violate its row unless 15s+6>64. A violation also requires 64r+35Y<15+6r, hence 58r+35Y<15 and r(58+35s)<50. Again r<18/25.

## Coverage

Run python3 -B research-campaign/goldman/eighth.py. It uses area.py for the monotone tail constants and rational enclosure of square roots, and seventh.py for the factorial weights. It covers [0,18/25] × [2,6] × [−1,1] in (r,s,cos θ) by the same rational bisection rule. Each box fails one necessary inequality. In row four, the test using the lower bound on Y is omitted if B might reach ten. The exact leaf counts for rows three through six are 1593, 405, 91 and 26 respectively. This proof has not been formalized in Lean.
