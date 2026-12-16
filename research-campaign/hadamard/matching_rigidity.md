# Matching rigidity for normalized sign Grams

**Informal theorem.** In any order n ≡ 3 mod 4 with n≥7, suppose
a sign matrix has row Gram products −1 and 3 off the diagonal,
and the 3s form a nonempty matching. Then n=7 and the matching
has size three. This is attained. The assertion concerns arbitrary
sign matrices, without a determinant threshold or a restriction on
the column Gram.

Normalize as in dual_cut.md. The original row sums are already
congruent modulo four because every pair has even Hamming distance,
so row normalization either flips all rows or none. Column flips
preserve the row Gram. Write R=(n+1)I−J+4A and C=(n+1)I−J+4B,
with A the matching and B integral symmetric with zero diagonal.
Let m be the matching size and h the sum of edge weights in B.

The identities of dual_cut.md for norms and parities apply unchanged.
Equality of traces of squares gives m=Σ_{i<j}(2Bᵢⱼ²−Bᵢⱼ)≥h.
With Z1=4u−1, one has Σ(2uᵢ²−uᵢ)=h and uᵢ≡deg_A(i)+m modulo two.
If m is even this forces h≥2m, impossible. Thus m is odd and
h≥n−2m, whence n/3≤m≤n/2. For n=11 this leaves only m=5.
The determinant lemma gives

    det R = ((n−3)(n+5))^m (n+1)^(n−2m)
            · (n+5+8m)/((n+1)(n+5)).

Indeed the matrix before subtracting J has matching block row sum
n+5 and singleton entries n+1. For odd m this positive determinant
has square class (n−3)(n+5+8m), which at n=11 is 448, impossible.

## The large-order obstruction

Suppose n≥15. Write S=Σuᵢ. Every integer t satisfies 2t²−t≥−3t.
Furthermore t ≤ (2t²−t)/3 + 2(t mod 2)/3, checked separately for
even and odd t. Consequently

    −m/3 ≤ S ≤ (m+2(n−2m))/3 = 2n/3−m.

In particular S≤n/3, so the total of the entries of Z has absolute
value at most n+4m/3. Put e=1/√n times the ones vector, a=eᵀRe
=1+8m/n in [11/3,5], r=Z1. Write x=|eᵀr|/√(na) and let y be
the perpendicular component norm divided by √(na). Then

    x²+y² = (n+8h)/(na) ≤ 1,
    x² ≤ (a+5)²/(36a) ≤ 169/297.

The last expression decreases to a=5. The restriction D of the
quadratic form R to e-perpendicular is at least (n−3)I since a
matching has least eigenvalue −1. The off-block vector b=Re−ae has
norm squared 16μ(1−μ) ≤ 32/9, where μ=2m/n≥2/3.

The determinant formula ensures invertibility. Thus rᵀR⁻¹r=n.
Divide its block inverse expansion by n, using D≥12I and
1−‖b‖²/(12a) ≥ 10/11. This yields

    1 ≤ (5/12)y² + (11/10)(x+‖b‖y/12)²
      ≤ (77/60)x² + (5/12 + (11/10)·7·32/(9·144))y² < 1.

The second line uses (s+t)²≤(7/6)s²+7t². The last strict bound
follows by substituting x²≤169/297 and y²≤1−x², a contradiction.

## Sharpness

At n=7 only m=3 survives. Take one initial row with a plus only
in the initial column. On the remaining six rows put minus in that
column, and put pluses on the six cyclic translates of {0,1,3}
in the other columns. Distinct translates intersect twice for the
three opposite pairs and once otherwise. This gives exactly the
required matching. The order-23 consequence removes the singleton
and two-vertex clique partitions except the all-singleton case.
