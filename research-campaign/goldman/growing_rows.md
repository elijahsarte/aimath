# A growing range of rows by suffix marking

Proof reconstruction and extensions by OpenAI Codex. Informal argument
with exact Python checks. Let φ be normalized univalent and P a complex
polynomial of degree at most p. The Goodman inequality holds for P(φ)
at n=p+h+1 whenever h≥1 and p≥2²⁴ h⁴. More precisely, for the input
column j put d=n−j. It suffices to have either

* j≥8d², or
* d≥4096 and h≤√d/32.

These are sufficient tests. The earlier singleton and pair theorems are
much stronger at h=1,2. This theorem concerns lifts only.

## The exact density

Use the ordered inverse-column paths and the Loewner convention of
singleton_paths.md. The output column is the coefficient at n of
the degree-p truncation of u(X)ʲ evaluated on φ. Since u(φ)=z,
it equals minus the omitted tail at n. Multiply it by (−1)^(h+1).
The resulting density relative to each inverse path of size d is

    Σ (−1)^(h+|S|) ρ(S),

over subsets S of its jumps with marked total size ≤h. To obtain ρ,
reorder the jumps by placing the unmarked ones first in original order
and then the marked ones in reverse order. Take the product of j plus
the preceding jump sum at each step, divided by that product for the
original order. Indeed the inverse flow matrix in singleton_paths.md
is triangular with unit diagonal and evolves by right multiplication
by the infinitesimal matrix. Its inverse evolves by left multiplication
by the negative of that same matrix. Iterating in a finite truncation
therefore gives the reversed integrals with one minus per marked jump.
The omitted tail keeps inverse intermediate degrees n−h through n.
Interleaving the two simplices gives exactly the subsets above, since
the factors in the driving function and integration variables are
unchanged. Passing to the limit and density follows as for that file.

At constant driver φ=z/(1+z)². The output of any lift divided by
(−1)^n n is a polynomial in n² of degree at most p−1 by expanding
each power of φ. Interpolating its values at 1²,…,p² gives the signed
column value D(p,p−j,h+1) after the indicated sign adjustment, since
the Lagrange weight at j² has sign (−1)^(p−j) and absolute value
∏_{i≠j}|(n²−i²)/(j²−i²)|, multiplied by n/j for the column.

## Insertion estimate

With any previously marked subset fixed, adding an unmarked jump of
size b slides it later through a consecutive string of jumps. For each
swap with c at prefix y (including j), the factor is (y+c)/(y+b).
For b=1 the ratio is at least one. For any b the product is bounded
above by using 1 in the denominator in place of b and extending the
string through the end, still using the actual prefix y. Equivalently,
if the current order has start values w_i=j+prefix_i then the upper
bound is

    ∏_{k>i} (w_{k+1}−b)/(w_k−b+1),

with final w_{L+1}=n, by multiplying the swap upper bounds directly.
Since w_k−b+1≤w_k, this is at most

    (n−1)/w_i · ∏_{k>i} (1−1/w_k).

Summing this last expression over i telescopes to
(n−1)(1−∏(1−1/w_i))≤d, by inserting all missing starts.
Thus the sum of insertion multipliers at each step is at most d.
Also the sum of weights of any family of markings obtained by adding
k new marks is at most d^k times the original weight, by following
one fixed construction order for each family member.

## Large d

Call a path good when it has m≥d/16 singleton jumps. Let T_l denote
the sum of ratios for l marked singletons alone. Adding q singletons
gives T_{h−q} ≤ T_h binom(h,q)/binom(m−h+q,q) ≤ T_h (h/(m−h+1))^q.
Indeed each extension does not decrease weight and each final set has
binom(h,q) parents. Apart from the positive T_h, every subset in the
density marks h−q singletons and at most floor(q/2) other jumps for
some q≥1. With x=h√d/(m−h+1)≤16/31, their combined absolute weight
relative to T_h is at most

    Σ_{q≥1} (x/√d)^q Σ_{l=0}^{floor(q/2)} d^l
    ≤ (x²+x/√d)/((1−x²)(1−1/d)) < 1/2.

Half of T_h therefore survives as a positive component. It has mass
B at least half the original mass of good paths. After rotating to
μ=∫f real nonnegative as in singleton_paths.md, its integral is at
most μ^h B in modulus. Indeed the good event for these marked terms
requires at least d/16−h singletons among the unmarked jumps. Thus the
h marked singleton variables are unrestricted apart from their mutual
order, integrating to μ^h/h! before interleaving.

The last half of the internal cut positions gives at least d/4−1
disjoint consecutive pairs with both cuts present with probability
at least 4/9, independently. Therefore the bad probability is at most

    2^(d/16) (7/9)^(d/4−1) ≤ 2·2^(−d/40),

using (7/9)^80<2^−28. Total absolute density on a bad path is at most
Σ_{l=0}^h d^l ≤ 2d^h by insertion. Consequently negative mass A is at
most 4d^h 2^(−d/40) V_d while B≥V_d/4. To have B≥8d³A it suffices
that 128 d^(h+3) ≤ 2^(d/40). This follows from log₂d≤3√d/16 by
monotonicity of (log d)/√d beyond 4096, and h+3≤5√d/64. Now the large
comparison of singleton_paths.md proves the desired inequality.

## Sparse missing cuts

Toggle the mark on the final jump. Its position in the reordered list
is unchanged, so its two appearances cancel unless marking it would
exceed the budget. A surviving subset with total r thus satisfies
r≤h<r+b_last and excludes that jump. There are at most binom(d−1,h)
such subsets by recording all marked unit positions and the first h−r
positions of the final jump. The all-singleton path has exactly that
many, all of positive sign and weight one. Let its net mass be C.

For a path with q≥1 missing cuts, the mass ratio to the all-singleton
path before marking is a product of q factors (d−i)/(2(j+i)).
Summing over such paths bounds the ratio by (d²/(4j))^q/q!.
Moreover every reordering ratio is ≤(1+d/j)^d≤exp(1/8)<2 if j≥8d².
Thus the negative mass A_q from these paths satisfies A_q/C≤2·32^(−q).

Use the block-maxima coupling of singleton_paths.md. Write Z₀ for the
product of f over all d original independent uniforms. Conditioning on
the order of block maxima does not change this symmetric product's law.
Z is obtained by replacing q factors by the respective block maxima.
Telescoping, Cauchy and the triangle inequality give

    |Z−Z₀|² ≤ 2q(q+1) Σ |f(x_i)−1|²

over the d original observations. Indeed each maximum is repeated at
most q times. The sum still has expectation 2dη after conditioning,
where η=1−μ. Thus E(1−Re Z) ≤ E|Z−Z₀|² + E|Z₀−1|²
≤ (4q(q+1)+2)dη ≤ 10q² dη.
In the small comparison of singleton_paths.md this gives the sufficient
test Σ(2+10q²)A_q ≤ C. It holds since
24 Σ q² 32^(−q)<1. Finally when p≥2²⁴ h⁴ and d<1024h², j≥8d².
For d≥1024h² the large test applies when h≥2. At h=1 use the
previous singleton theorem.

Run python3 -B research-campaign/goldman/growing_rows.py to verify the
constants and finite path identities on 19,680 marked subsets. This is
neither a Lean verification nor a proof of the unrestricted conjecture.
