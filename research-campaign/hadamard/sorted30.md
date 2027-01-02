# Pricing all nested pairs of cuts

OpenAI Codex. A refinement of the residual price tests in price30.md.
This derivation is informal, with exact computational comparisons.

Put the remaining vertices of positive residual degree in order of
nondecreasing trial coordinate x. Let Δᵢ denote the difference between
coordinate i and the preceding coordinate. With β the least coordinate,
write z=x−β1 as a sum of Δᵢ times suffix indicators. Write A for the
unknown adjacency and Nᵢⱼ for the sum of A over suffix i by suffix j.
Then

    zᵀAz = Σᵢⱼ Δᵢ Δⱼ Nᵢⱼ.

For i≤j take L before i, R from j on, and M in between. If r and l
are the residual degree sums of R and L, then Nᵢⱼ=r−e(L,R).
For an upper bound on e(L,R) sum min(dᵥ,|R|) over L, and also
use the symmetric bound with sides reversed. Each lower bound
comes from one of the following counts, on either side.

* Each vertex of L has at least max(0,dᵥ−|L|−|M|+1) neighbors in R.
* The l incidences on L can use at most |L|(|L|−1) internally and
  at most the residual degree sum on M across the L to M cut.

At i=j additionally round inwards to the parity of l. If a simple
completion exists all these bounds hold together. Because every Δᵢ
is nonnegative, substitution gives upper and lower estimates on
zᵀAz. They need not come from consistent choices of the cut sizes.

For the lower matrix price define H(x,y)=(m(x+y)−dᵀx_vector)²,
where the dot product uses all trial coordinates. Then

    Σᵤᵥ Aᵤᵥ H(xᵤ,xᵥ)
      = Σᵤ dᵤ (2 H(xᵤ,β)−H(β,β)) + 2m² zᵀAz.

Use the lower estimate on the last term. The upper matrix price
uses H(x,y)=m²(x−y)² instead, with −2m² zᵀAz and the upper estimate
on the quadratic form. The costs use both orientations just as
the earlier estimates did. All intermediate products here fit signed
128 bits by the coordinate bounds of price30.md, since at most 23²
products occur and every scaled edge difference is below 2⁴⁰.

Run `python3 -B sorted_audit.py` for 51,620 exact graph and price
comparisons over all nonempty simple graphs through six vertices with
maximum degree at most three, two trial assignments and both signs.
Run `python3 -B sorted30.py` for all 148,806 fixed assignments.
The upper and lower cut refinements exclude an additional 2,184 and
146 assignments respectively. The remaining 74,728 assignments
account for 139,527,887,717 unpruned outputs. As in price30.md,
only trial selection is numerical. The final inequality comparisons
are exact.
