# Small signed support of the inverse label modulo an odd number

OpenAI Codex. Informal obstruction independent of testing whether
the Gram determinant is square. Assume an invertible order-23 sign
matrix Z with binary products on both axes. Write R=ZZᵀ, C=ZᵀZ
and r=Z1. Suppose Rx=Lr with integer x,L. Let p>1 be odd, p|L,
and let s be any vector congruent to x modulo p, with entries 0,1,−1
and exactly 2p nonzeros.

Compute y=Rs/(2p), k=sᵀy/(2p) and t=sᵀr/(2p). Then y,k,t are integral,
0≤k≤23, |t|≤k, t≡k modulo two, and

    24k − 2k² + t² ≤ yᵀy ≤ 20k + 2k² + t².

Indeed Zᵀx=L1, so every entry of Zᵀs is divisible by p. Each entry
is a sum of 2p signs and hence even. It is therefore 0 or ±2p.
Write w=Zᵀs/(2p). Then y=Zw, k=wᵀw and t=1ᵀw, proving the first
conditions. Write C=24I−J+4B for the binary column graph. On the
a=(k+t)/2 positive and b=(k−t)/2 negative coordinates of w, an
edge contributes 8 for equal signs or −8 for unequal signs in
4wᵀBw. Therefore

    24k−t²−8ab ≤ wᵀCw ≤ 24k−t²+8(choose(a,2)+choose(b,2)).

Substitution gives the asserted bounds.

## A genuine failure of the singularity-only test

Run `python3 -B support_mod.py`. The graph in EXAMPLE with sign
labels ROWS is a 30-edge candidate in profile 19. It appeared in
a modular elimination with a zero pivot. Exact integer elimination
shows that the inverse-label condition really is saturated. Namely
L=189 and

    x=(42,105,108,63,63,−9,−9,69,69,60,60,45,45,45,45,51,51,
       49,49,49,49,49,49)

give Rx=Lr and rᵀx=23L. Hence 23R−rrᵀ is singular. If a sign
realization existed, the opposite Gram would be binary, since
rᵀr=23+8·30 demands equality of the opposite edge weight and
the row edge count as in degree_two.md. Take p=3. The last six
entries of x become ones, and the others vanish. The test gives
k=5, t=3 and yᵀy=167, exceeding the upper bound 159. Independently,
the determinant 6,982,952,955,561,154,475,175,444,480,000 is
nonsquare, also ruling out this candidate. Neither test alone
resolves all 30-edge graphs.
