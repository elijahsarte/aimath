# All rows for complex quintics of a real univalent function

**Informal theorem.** Let φ be normalized univalent on the disk
with real coefficients. For any complex polynomial P of degree
at most five, f=P(φ) satisfies all Goodman rows at p=5. The
result applies also after rotating the input disk or applying
an affine normalization to φ. This is a genuine five-valent
family. The first column fails the unrestricted coefficient
transfer test in typical_sharp.md, so a coupling between orders
is needed.

## The exceptional basis vector

Normalize f(0)=0. The first five coefficients determine the
polynomial by triangularity, so it suffices by linearity to take
each unit basis vector in those coordinates. As g=f/φ is a
polynomial of degree at most four in φ, typical_columns.md
supplies its Goodman bounds at p=4. That result also proves
all columns except f=z+O(z⁶).

Consider that column and use h=φ/z, ψ=1/h, μ=h₁, δ=2−|μ|
and V as in typical_lift.md. Since g agrees with ψ through
degree four we have exactly

    b_{5+j}=Σ_{a=1}^j h_{j−a} Yₐ,    Yₐ=g_{4+a}−ψ_{4+a}.

At each a let A,B,C,E denote the Goodman weights at parameter
four, row 4+a, indices 1,2,3,4. Put Mₐ=2A+B. Then

    |Yₐ|≤ A|μ| + B|1−V| + C|ψ₃| + E|ψ₄| + |ψ_{4+a}|.

The target at row 5+j is Σ(j−a+1)Mₐ by lifting.md.

If δ≥1/10 the area estimate of typical_columns.md already
gives |Yₐ|≤Mₐ. Indeed

    B²+C²/2+E²/3+1/(a+3) ≤ (B+A/10)².

At a=1 the weights are 42,48,27,8 and this is direct. Divide
by B². Then C/B, E/B and 1/[(a+3)B²] decrease while A/B
increases by the same
weight-ratio calculation as before.

Suppose now 0≤δ≤1/10, so V≤4δ≤2/5. Using the resolvent
estimate |ψᵢ|≤(i−1)V for i≥3 gives

    |Yₐ| ≤ Mₐ+δ Tₐ,       Tₐ=4(2C+3E+a+3−B)−A.

Here 2C+3E+a+3−B is positive. In fact C/B decreases to
(3/2)(2/7)=3/7 and E/B to (4/2)(2·1)/(7·8)=1/14,
so 2C/B+3E/B≥15/14. We have

    T₁,…,T₅ = 94, 184, 133, −492, −2593.

Since Tₐ/B decreases, Tₐ remains negative from four onward.

## Recovering the first-offset loss

Y₁=b₆. In the exceptional column P is the degree-five Taylor
truncation of the local inverse of φ. Consequently

    b₆=−[z⁵]ψ(z)⁶/6.

For example substitute w=φ(z) in the coefficient residue for
the inverse and integrate by parts. Put x=|μ|=2−δ. Taking
absolute values and adding even a second copy of |ψ₅| gives

    |Y₁| ≤ x⁵ + 10x³(1−V) + 10x(1−V)²
             + 20x²V + 10(1−V)V + 15xV + 8V
          = x⁵+10x³+10x + (−10x³+20x²−5x+18)V + (10x−10)V²
          ≤ 132−100δ.

Indeed on [1.9,2] the base polynomial has derivative ≥182 and
the linear coefficient of V decreases from less than 13. Also
10V²≤16δ. Thus we gain at least 194δ over M₁+δT₁.

## Finishing all rows

Write Sⱼ=Σ_{a=1}^j(j−a+1)Tₐ. At j=1,…,5 the values are
94, 372, 783, 702, −1972. The running sum of T is negative
at four and remains so, hence S stays negative from five on.
For j=1,2,4 the gain 194jδ pays for Sⱼδ. For j=3 also use
|h₁|=2−δ for the term a=2. This saves an additional
δ(M₂+δT₂)≥891δ, more than needed. Thus every row holds.

Run python3 -B research-campaign/goldman/quintic_lift.py.
The exact checks cover 150 offsets and 1350 independent inverse
coefficient examples. The nonlinear argument remains informal.
