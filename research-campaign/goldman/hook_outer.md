# Intermediate powers with independent complex factors

OpenAI Codex. Retain g,p,k,s,L,ρ of [hook_complex.md](hook_complex.md).
Take c=32 for p=10,…,12, c=20 for p=13,…,15, and c=16 for
p≥16. For independent complex β₁,…,β_{s−1} with |βᵢ|≤1/c put

    Q(w) = ∏ᵢ (1+βᵢ w),     P(w) = w^p + a w^k Q(w).

The outer polynomial now allows every intermediate power. Suppose

    (9L/40)^s ≤ |a| < ρ^s / ∏ᵢ (1+ρ|βᵢ|).

Then f=P∘g is exactly p-valent and satisfies all Goodman inequalities
strictly. Indeed the ratio ρ/(9L/40) is at least 47/45 by using
L≤1+9ε/2 and comparing the affine functions at the two endpoints.
Each factor 1+ρ|βᵢ| is smaller than this since ρ≤47/128. Hence the
annulus is nonempty. On |w|=ρ the leading power of P strictly
dominates the remaining terms. As before, all sufficiently small
regular values have p distinct preimages inside this disk. These
points lie in the image of the univalent g.

## Paying for the outer factors

Use the weighted norms M,N of hook_complex.md. We have M(g)<4
by summing the Koebe series at r=3/5 and adding the bounds
εr and (εr/8)(3/8). Thus the inverse of Q(g) has M at most
∏ᵢ(1−4|βᵢ|)^{−1}, by geometric expansion. Applying that inverse
to g^k Q(g) gives

    N(g^k Q(g)) ≥ (1−3/136)^k S ∏ᵢ(1−4|βᵢ|),

where S is the positive comparison from hook_valent.md. On the
numerator side, each factor in the second term can be written

    (1−z)² (1+βᵢ g) = (1−z)² + βᵢ (1−z)² g,

with absolute coefficient sum at most 4+L|βᵢ|. One additional
factor (1−z)² remains since there are s−1 factors. The absolute
coefficient sum of (1−z)^{2p} f is therefore at most

    L^p + |a| L^k 4^s ∏ᵢ(1+L|βᵢ|/4).

Using L/(1−3/136)<8/5 and the lower bound on |a|, the following
strict inequality suffices by hook_optimal.md.

    (1−4/c)^{s−1} S >
       2p (8/5)^k [(40/9)^s + 4^s (1+25/(64c))^{s−1}].

For p≤30 check directly. For p≥31 observe 4(1+25/(64c))<40/9
and use the Vandermonde estimate of hook_valent.md. It suffices
that binom(2(p+k),s)(5/8)^k(27/160)^s exceeds 16, since
(3/4)(9/40)=27/160. The adjacent ratio decreases with k by the
same calculation there. At both endpoints check p=31,32,33, then
advance by three. The six polynomial tests now use 5/8 and
27/160 as the exponential factors.

Run python3 -B hook_outer.py. All 147 direct cases and the six
polynomial comparisons pass exactly. The general proof is informal.
