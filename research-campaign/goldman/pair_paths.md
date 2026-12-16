# Third excess row by two singleton insertions

**Informal theorem with exact finite checks.** For every p≥79 the
n=p+3 Goodman inequality holds for all complex polynomials of degree
at most p in a normalized univalent function. It also holds columnwise
for every d=n−j≥81 regardless of p, where j is the input index. This
is a result for polynomial lifts only.

Use singleton_paths.md including the ordered path weights w, total
mass Vₛ, normalized driver mean μ, inverse powers aₛ and phase estimate
(2). Let ν=2∫₀¹ x f(x)² dx. The inverse expansion gives u₂=2μ and
u₃=u₂²+ν. Therefore [z³]φ=u₂²−ν. Negating the output of column j at
n=p+3 gives

    a_d − (n−1)u₂ a_{d−1} − (n−2)ν a_{d−2}
        + (n−1)(n−2)u₂² a_{d−2}/2.                              (1)

At constant driver this equals

    V_d − 2(n−1)V_{d−1} + (n−2)(2n−3)V_{d−2} = D(p,p−j,3)

by the factorial formula.

## Accounting for marked jumps

For each path with m singletons, (1) has signed density relative to
its original density in a_d given by 1−S−Q+T. Here S sums all
one-singleton insertion ratios, Q sums insertions of a single jump
of size two, and T sums insertions of unordered pairs of singletons.
In T each pair occurs twice in the product, canceling the factor 1/2.
If a jump b=1 or 2 starts at prefix h, its individual ratio is

    (n−b)/(j+h) ∏_{r>h} (j+r−b)/(j+r),

where the product runs over later jump starts r. This follows by
deleting the jump and comparing the prefix factors. For b=1 this is
at least one as in singleton_paths.md. Deleting either singleton of
a marked pair first gives its pair ratio as that single ratio times
a second single ratio with d and n reduced by one. Hence

    S≥m,    2T≥(m−1)S,    S≤m(n−1)/j.

Also Q≤floor((d−m)/2)(n−2)/j. A useful uniform bound is Q≤d.
Indeed drop all factors from later jumps of sizes other than two in
the product for Q. The resulting sum telescopes to

    (n−2)/2 · [1−∏_{h starting a double jump} (1−2/(j+h))].

For j=1 the product is at least −1, and for 2≤j≤d it is nonnegative.
For j>d use the preceding floor bound instead.

## Small d

The all-singleton path has S=d, Q=0 and T=binom(d,2). Its net
mass is C=binom(d−1,2) 2ᵈ binom(j+d−1,d) and its integral is Cμᵈ.
Put

    q=min(d, floor((d−m)/2)(n−2)/j),
    e(m)=max(0,q+m(n−1)/j−1)             if m<3,
    e(m)=max(0,q−(m−1)(m−2)/2)           if m≥3.

The density 1−S−Q+T is at least −e(m) by the preceding bounds.
Consequently the total negative mass A is at most Σ w e(m).
The small-degree test of singleton_paths.md applies unchanged to
any such negative part. In particular it suffices to have

    (d²+2) Σ w e(m) ≤ C.                                           (2)

Each w/C is nonincreasing with j by the missing-cut formula, as is
e(m). The script checks (2) at j=82−d for 3≤d≤51. The largest
left/right ratio is below 0.48.

## Large d

Take k≥3 with 3k(k−1)≥8(d+k−1). If m≥k then

    1−S−Q+3T/4 ≥ 1−d+(3(m−1)/8−1)m ≥ 0.

Thus at least a quarter of the pair insertion density survives on
these paths. Let L(s,r) be the probability that a size s path has
fewer than r singletons under its original normalized mass w/Vₛ.
By interleaving, the surviving quarter on m≥k has mass

    B=(n−1)(n−2)V_{d−2} [1−L(d−2,k−2)]/2

and absolute value at most μ²B. Indeed the lower path has at least
k−2 singletons and the two independent inserted variables are
unrestricted. The negative mass can only arise on m<k and is bounded by

    E=2(n−1)V_{d−1} L(d−1,k−1) + (n−2)V_{d−2} L(d−2,k).

Since μ²≤μ after rotation, the large-degree comparison of
singleton_paths.md applies provided B≥8d³E. Equivalently it suffices
that

    32d³ [ 2(2j+2d−3) L(d−1,k−1)/((d−1)(2j+d−1))
             + L(d−2,k)/(2(n−1)) ] ≤ 1−L(d−2,k−2).               (3)

Each L is nonincreasing in j by coupling the cuts, since adding a
cut never removes an existing singleton. The multipliers on the left
are also nonincreasing. Test j=max(1,82−d) for 52≤d<1024 and use
the least admissible k. For small d in (2) the same k suffices for
truncating the distribution since e(m)=0 thereafter.

The exact recurrence starts with cut zero present. At each new
position r=1,…,s including the forced final cut, multiply by s−r
for absence or 2(j+r) for presence, normalizing by their sum.
Count a singleton when both the previous and the current cut are
present. At s≥98 bound L(s,h) by 4^{h−1} E[4^{−m}] instead,
weighting each consecutive pair of cuts by 1/4. The upper bound
retains monotonicity. The largest ratio in the finite test of (3)
is below 0.93.

For d≥1024 choose r=floor(√d/2)≥16 and k=floor(7(r+1)/2)+1.
This is admissible since k≥7√d/4 and
3k²−11k+8−8d≥19d/16−77√d/4+8>0. For s=d−1,d−2 the cuts
from ceil(s/2) to s−1 have probabilities at least 2/3. They give at
least r²−1 independent disjoint pairs, each producing a singleton
with probability at least 4/9. Thus all L in (3) are at most

    Z=3^{floor(7(r+1)/2)} (19/27)^{r²−1},

using the expectation of 3^{−m}. The left side of (3) is at most
160d² Z since 4/(d−1)+1/(2d)≤5/d. Finally

    (160·(4(r+1)²)²+1) Z < 1

holds at r=16 and consecutive ratios are bounded by
(18/17)⁴ 3⁴ (19/27)³³<1. This completes the large-degree test.

Run python3 -B -X utf8 research-campaign/goldman/pair_paths.py.
Both finite tests, the infinite tail constants and 3,060 direct
marked path checks passed. The proof is informal. The thresholds
are sufficient, with no assertion of optimality.
