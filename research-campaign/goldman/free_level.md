# Moving the target level by using monicity

**Informal theorem with exact comparisons.** Let p≥100 and let f be
analytic and at most p-valent on the disk. Choose **any** value w
with p preimages aᵢ counting multiplicity and write

    g=(f−w)/c=P exp(pT),    P=∏(z−aᵢ),    T(0)=0.

Assume |T'(0)|≤.1 and either of the following.

* All |aᵢ|≤.10.
* The three tests and open radius condition of root_spectrum.md
  hold and ∏ |aᵢ|≤.30ᵖ.

Then every Goodman row holds strictly. There is no requirement
on the number of preimages of f(0). In the second case any root
at zero automatically satisfies the product condition.

## The constant term omitted by the conjecture

Use the kernel.md notation A=exp(pT), B=1/A, dₙ=[zⁿ]g. The
kernel identity now extends to k=p because d₀ need not vanish.
For each 0≤k≤p put Cₖ=y^{-k} M_B(y) with the inverse radius
used in polynomial_flux.md, taking C₀=1 and y=.5 for k=p.
The latter paper and root_spectrum.md bound every kernel by

    |H(j,k)| ≤ .67 Dⱼ Cₖ.

None of the analytic estimates used to bound the two growth
factors requires an origin root. The choice y=.5 for k=p is
admissible since the short estimate uses either order of the
two radii and the long estimate only requires y≤.5.

The product hypothesis implies

    |d₀| Cₚ ≤ (.30 · 2 · 1.58)ᵖ < 1/200.

The missing constant can now be absorbed. Since P is monic,

    1 = [zᵖ](gB) = Σ_{k=0}^p d_{p−k} Bₖ.

Put S=Σ_{k=0}^{p−1} |d_{p−k}| Cₖ. By Cauchy, |Bₖ|≤Cₖ,
so S≥1−|d₀| Cₚ>199/200. Thus

    |dₚ₊ⱼ| ≤ .67 Dⱼ (S+|d₀| Cₚ)
            < .67 (200/199) Dⱼ S < .68 Dⱼ S.

The inverse comparisons of polynomial_flux.md still hold with
.68 replacing .67 in (4) of kernel.md. For the smallest indices
the closest comparison is .68·.69·2·20/19<1. The intermediate
comparison is checked at k=6, and the large ones at both
endpoints for p=100 through 103 with the previous induction
ratios unchanged. Consequently the last expression is below
the Goodman sum by the exact multiplier factorization.
Multiplying by |c| gives the claim for f.

Run python3 -B research-campaign/goldman/free_level.py. It checks
the product loss, the reserved margins and the prior root,
kernel and radial certificates. No Lean verification. If no
suitable target value exists, the argument gives no conclusion.
