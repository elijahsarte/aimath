# Retaining the direct deficit in the leading odd term

OpenAI Codex. Informal theorem. Every complex polynomial of degree
at most p composed with a normalized univalent map satisfies the
Goodman row n=p+1+h for h≥1 and **p≥180h**. See log_paths.md
and signed_tail.md for notation and the earlier bounds.

## Adjusting the two series ranges

Handle h=1,2 as before and take p≥540. The high-column result
d≤p/18 still holds. Use the log_paths.md cap for L unchanged and
replace the higher J cap by (.21,.72,2.87) at x=1/18, charging
the Euler derivative at p=540. Split d into d≥24, 15≤d≤23,
9≤d≤14 and d≤8. In the first three ranges use x=1/18,1/23,1/36
respectively, multiplying both higher caps by 18x since every
exponent is at least one. The reciprocal induction is unchanged
and the two comparisons pass with exponents 23,14,8. The last
range has d≤p/64.

Take d>p/18 and use x=1/180 for direct powers. The previous
reciprocal cap (.7,.125,1) and the universal L caps give a direct
nonlinear cap (.025,.042,.126). At μ<.8 one can still use the
factorial envelope 1.65, hence |Y₀|≤.825³. At μ≥.8 the direct
ratio has real part ≥1.575, reference ≥2 and real deficit ≥1.874η.
Its inverse has cap (.64,.02,.68). As M(1.825x)<1.05, the step
cap of signed_tail.md remains (1.38,.13,1.5).

## An improved loss inequality

Write U=|Y₀|², T=1−U and D=1−U|α_s|². Every direct ratio costs
at most 1−1.4η in squared modulus relative to Koebe, by

    (1.874(2+1.575)−.042²)/2.006² > 1.4.

There are h≥3 ratios, so T≥3η by concavity of 1−(1−1.4η)³
on [0,.2] and T≥4.2ηU by Bernoulli on the reciprocal.

Let f be a lower bound on the fraction of singletons outside
the exceptional paths. Put b=1/f, here between 2 and 7.
For one insertion there is no loss from depleting the singletons.
Thus δ₁≤b(1−μ|α_s|²)+.02η≤7.02D as in signed_tail.md.
Keeping the factor U in the first signed interaction gives

    E₁ ≤ T+U(δ₁+1.5η+.13√(2δ₁η))
       ≤ bD−(b−1)T+(b+1.52)ηU+.3D ≤ (b+.3)D.

Indeed U(1−|α_s|²)=D−T, η≤D/3 and 4.2(b−1)≥b+1.52.
This avoids counting the direct deficit twice.

For r≥2 and s≥ah, use λ=1/(f−1/(a+1)) since r/t≤1/(a+1).
The insertion argument yields δ_r ≤ ((r/2)λ^r+.02)D, by
1−μ^r ≤ (r/2)(1−μ²) and U≤μ². Young's inequality bounds
the mixed term .13·2^r√(2δ_rη) by .1δ_r+.085·4^r η. Hence

    E_r/D ≤ 1.022+.55r λ^r+(3.1^r+.085·4^r)/3.

## Concentration and signed summation

Use consecutive upper bounds d≤p/c with the last row unrestricted.
The table lists s/h lower bound a, Markov weight w and f.

    c    a    w     f
    16   9   23    4/9
    11  10   18    2/5
     8  15   11    4/9
     4  21    7    1/3
     2  44    3    1/5
     1  89    -    1/7

For the first five ranges average missing probability ≤1/(4c−2)
and threshold t(1−f)/2 give exceptional cost ≤.02η at t≥3a+1.
The last range uses parity_paths.md with f=1/7, giving probability
≤16·2^(−11t/70), sufficient from 268. With τ=2.006/((2−1/c)a)
the low-μ test holds. In the signed comparison use the displayed
E_r/D bounds directly, summing geometric series and their derivatives
on each parity. The largest negative fraction is below .91.

Run python3 -B research-campaign/goldman/retained_deficit.py.
All endpoint and series estimates are rational. The analytic
argument is informal, with no new Lean or general valence result.
