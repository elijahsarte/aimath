# Retaining the full contrast in the active correction

OpenAI Codex. Informal order-23 result in the notation of
price_resolvent.md. For one trial q and a, write Dᵢ=24+4dᵢ,
hᵢ=(a(Lq)ᵢ−eᵢ)/Dᵢ on active sites, hᵢ=0 elsewhere and

    δᵢⱼ = (4−a)(qᵢ−qⱼ)+4(hᵢ−hⱼ).

For every proposed star at i add to its earlier price

    Σ_{j∈Nᵢ} min δᵢⱼ²/8,

where the minimum ranges separately over available proposals at j
which also specify the edge ij. Indeed the exact difference between
the budget f(W,q) and the sum of the earlier prices is

    f(R,q+h) + (Σ hᵢ)² + Σ_{ij edge} δᵢⱼ²/4.

This follows by keeping the nonnegative Laplacian square in the
resolvent proof. A genuine completion has f(R,q+h)≥0. Its true
edge contributes δᵢⱼ²/8 to each endpoint and each independent
minimum is at most that contribution.

price_nearest.hpp tabulates 4hⱼ over the remaining options
at j declaring i and performs a binary search on each sorted
list. All evaluations use exact integers. In the prior budget
units the added price is floor(δ'²/(8·2016)) per directed edge,
where δ'=2016mSδ and S=2²⁸. The guard on the field sum bounds
the field by 2⁵² and the additional shift by 2⁵¹. Thus the
differences fit the signed 64-bit arithmetic. The square fits
128 bits and all prices retain the headroom of price_block.md.
Initial pruning only uses the smaller original prices.

Run python3 -B price_nearest_audit.py. On all nonzero graphical
subcubic degree vectors through six sites, with seeded q,e and
a=2+n, exact C++ pricing accepted all 2,038 minima computed by
independent exhaustive Python edge sets and rejected 1,101 budgets
one below minimum. These are tests of the discrete lower bound.
No Lean claim. Full representative replay uses price_nearest.py.

## Complete profile 14 replay

Among 7,312 representatives the resolvent stage eliminated 41
after the earlier branch screens, and the nearest comparison
eliminated one more. The remaining 3,808 representatives represent
30,455,549,763 recursive outputs and span 2,137 lists. The 30
list cuts include five previously excluded by price_recursive.py.
Run python3 -B price_nearest_cross.py. Deduplication leaves
2,088 lists before energy. Twenty-one of the 25 new cuts passed
energy, reducing the combined upper bound from 1,913 to 1,892.
