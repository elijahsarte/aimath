# A quantitative near-Koebe restriction on a failed even split

Use the notation and assumptions of the even-parameter application
in coupled_norm.md. Assume in particular the lower polynomial in φ
satisfies all its parameter-m inequalities. Put δ=2−|[z²]φ|.

**Informal theorem.** The first-column Goodman inequalities all hold
at 2m if m≥16 and δ≥100/m^{5/2}. For 2≤m≤50 it suffices instead
that δ≥4/(m² floor(√m)). For a sequence of failures under the
stated hypotheses with m tending to infinity,

    limsup m^{5/2} δ ≤ (3/2)√(2π).

This conclusion holds without real symmetry. It does not establish
that the lower polynomial condition is automatic.

## Discounting the inverse coefficients

Let U(X)=X(1+U(X))² with U(0)=0. By the classical
[Loewner inverse coefficient theorem](https://api.pageplace.de/preview/DT0400.9783110560961_A33481666/preview-9783110560961_A33481666.pdf#page=21),
the local inverse u of the normalized univalent φ satisfies
|uₙ|≤Cat(n)=[Xⁿ]U. At degree two |u₂|=2−δ exactly. For
0≤d≤δ therefore

    |vᵢ| ≤ [X^{m+1}](U−dX²)ⁱ = Vᵢ−Δᵢ.

Here and below V=V(m) is vec(m) in coupled_norm.py, extended by
zeros. For m≥16 put Lᵢ=i V(m−2)_{i−1}, with L₁=0. Bonferroni gives

    d Lᵢ(1−md/4) ≤ Δᵢ ≤ d Lᵢ ≤ d(m+1)Vᵢ/2.

Indeed the first subtracted term is dLᵢ and the second restored
term is binom(i,2)d² [X^{m−3}]U^{i−2}. The latter coefficient
is at most half [X^{m−1}]U^{i−1} since U₂=2. This also gives
the final inequality. Bonferroni applies coefficientwise by
weighting every factor of degree two by a survival probability
1−d/2.

Write S=Σ Vᵢ Lᵢ and N=‖V‖²=Cat(2m+1). Thus, when md≤2,

    N−‖v‖² ≥ Σ Vᵢ Δᵢ ≥ d S/2.

For asymptotics if md tends to zero the sharper lower bound
(2−o(1))d S follows from expanding (Vᵢ−Δᵢ)².

## Central height bound

We claim S≥√m N/128. Set W=V(m−2), so ⟨V,W⟩=Cat(2m−1)
by the split-path argument of coupled_norm.md. For i≥2,
W_{i−1}≥Wᵢ/2 by the binomial formula. Under the probability
weights proportional to VᵢWᵢ at least half the mass lies at
i>√m/2. Indeed the elementary central-binomial bounds

    4^r/(2√r) ≤ binom(2r,r) ≤ 4^r/√(3r+1)

follow by induction for r≥1. For m≥100 put x=√m/2≥5.
Use Σ_{i≤x} i²≤(6/5)(11/10)x³/3 from the exact sum of squares.
The upper binomial bound on both factors gives

    Σ_{i≤x} Vᵢ Wᵢ ≤ 4^{2m}(6/5)(11/10)m^{3/2}/[72(m²−1)^{3/2}].

Divide by the lower bound 4^{2m−1}/(4m√(2m−1)) for their
full sum. The ratio is at most

    (6/5)(11/10) · (16/72) · (3/2) · (100/99)² < 1/2.

For 16≤m<100 the script checks the half-mass statement exactly.
Consequently S≥√m Cat(2m−1)/8≥√m N/128.

Now take d=100/m^{5/2}. Then md≤2 and the relative norm loss
is at least 100/(256m²). The relative deficit required by (2)
in coupled_norm.md is at most

    6/[(2m+1)(8m+2)] + 1/binom(2m+1,2)²
      ≤ (3/8+1/(4m²))/m² < 100/(256m²).

For 2≤m≤50 use d=4/(m² floor(√m)) and expand
(U−dX²)ⁱ exactly. The script verifies (2) directly in these cases.

## Asymptotic constant

In fact S/(√m N) tends to √(2/π)/16. To see this put x=i/√m.
Stirling's formula uniformly on bounded x gives

    binom(2r,r−l) = (1+o(1)) 4^r exp(−x²)/√(πr)

for r=m±1 and l=i or i−1 with 0≤l≤r. The ratios of these
binomials to their central terms are at most exp(−l²/(2r)),
by multiplying (r−s+1)/(r+s) for s=1,…,l. This bounds the
scaled tails by an integrable polynomial times a Gaussian.
Thus S/(√m ⟨V,W⟩) tends by Riemann sums to

    ∫₀^∞ x³exp(−2x²) dx / ∫₀^∞ x²exp(−2x²) dx = √(2/π).

Finally ⟨V,W⟩/N tends to 1/16. For failures the preceding
finite bound forces mδ→0. Set d=δ and use the sharper norm-loss
bound with the required relative deficit (3/8+o(1))/m².
Rearranging gives the stated limsup.

Run python3 -B research-campaign/goldman/inverse_deficit.py.
It checks 185 exact height and moment budgets and 49 direct
inverse-vector tests. The proof is informal, with no Lean claim.
