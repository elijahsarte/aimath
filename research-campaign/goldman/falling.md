# Keeping the falling numerator

OpenAI Codex. Informal theorem with exact rational bounds. For every
normalized univalent φ and polynomial P of degree ≤p, the Goodman
row for P(φ) at n=p+1+h holds for h≥1 and **p≥110h**. The high
columns d=n−j≤p/18 separately hold at p≥330. This uses chord.md,
linear_rows.md and their conventions. The first two rows are covered
as before.

## Direct and Euler bounds

For p≥330 evaluate the Euler derivative conservatively at 324.
The higher J cap at 1/18 becomes (.212,.74,3.002). For d≥19,
17–18, 15–16, 12–14, 9–11 and 6–8 use radii 1/18, 3/55, 1/19,
1/21, 1/24 and 1/30. Check the squared and factorial comparisons at
the smallest d−1 in each range. Smaller d satisfy d≤p/64.

For d>p/18 take direct radius 1/110. The nonlinear direct cap from
the universal L is (.043,.076,.24), allowing the μ<.8 envelope 1.65.
Otherwise direct ratios have real part ≥1.557, real deficit ≥1.76η,
and squared savings ≥1.54η relative to the reference square. Thus
T≥3η and T≥1.54hηU. The reciprocal formula and M(1.825/110)<1.077
give normalized step cap (1.4,.17,1.68). Taking powers, the imaginary
component is ≤.17r·1.4^(r−1)≤.17·2^r. The real component is

    ≤ r·1.68·1.4^(r−1)+binom(r,2)·.17²·1.4^(r−2)
    ≤ 1.7r·1.5^(r−1)

by Bernoulli, valid also for r=1 by omitting the second summand.

## Signed sum

Use the consecutive d ranges of falling.py with upper bounds p/c
(the final c=1 is unrestricted). If the previous bound was p/v,
put a=110/v−1 so s>ah, and set S=floor(ah)+1. Put
g=2.01/(2−1/c). In the linear_rows.md coefficient ratio retain
the numerator decrease. Then

    t_r ≤ ∏_{i=0}^{r−1} g(h−i)/(S+1+i).

For 3≤h≤15 use these factors and the reciprocal density bound

    L_r = ∏_{i=0}^{r−1} 1/(f−(1−f)i/S).

For h≥16 use t_r≤(g/a)^r and chord.md's pairing, costing
1/[f(f−(1−f)/a)] per pair and λ=1/(f−(1−f)/a) for an unpaired
index. Always use L₁=1/f for the first loss.

The singleton fractions f are specified in check() in hundredths,
for h from 3 through 10, holding the last value through 15 and
optionally increasing it at 16. For c≥2 use the binomial moment
or Markov estimates of chord.md at t≥S+1. The weight is the integer
part of (4c−3)u/(1−u), at least two, with u=(1−f)/2. For t≥150
use only Markov and verify the consecutive ratio. At c=1 take
f=.1 and parity_paths.md yielding 16·2^(−t/5). Thus all exceptional
losses are ≤.25η.

For E₁ use Young with .025δ₁+.58η, yielding E₁≤1.025D/f by the
same calculation as chord.md with 1.54h in place of 4.8.
For r≥2 put k=1.1L_r. Young costs .1δ_r+.145·4^r η.
Using T≥1.54hηU on the negative term gives

    E_r/D ≤ k + max(0,1.54h(1−k)+kr+.275
                       +1.7r·1.5^(r−1)+.145·4^r)/3.

When h≥16 put h=16 on the right. Sum the odd and positive even
t_r E_r/D bounds and the unweighted t_r bounds separately as O,E
and o,e. For h≥16 truncate at 100 and charge each omitted tail
5·101 z^101/(1−z)² where z=max(λ,4)g/a<1, since each summand is
bounded by 5r z^r. The signed comparison gives

    2(O+2(oE+eO)) < 1,       .825^h+2(o+e) < 1.

This settles both driver regimes. Run python3 -B falling.py.
The maximum signed loss bound is below .995. The script checks
the scalar estimates exactly. There is no new Lean theorem or
unrestricted valence conclusion.
