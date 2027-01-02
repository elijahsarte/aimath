# Exact cost of changing the comparison series

OpenAI Codex. In the notation of star_power.md let H(V) be the
upper triangular matrix with entry V[j−i] for j≥i, zero below
the diagonal. Then H(U)H(V)=H(UV) by finite convolution modulo
degree d+1. In particular the change from q(A) to q(B) at fixed
T is H(exp(B−A)), without separate absolute bounds on T.

In the factorial norm on q the induced norm of H(V)−I for V₀=1
is exactly

    Σ_{j=1}^d d!/(d−j)! |Vⱼ|.

Indeed column i divided by its input weight costs this expression
with d replaced by i. The costs increase with i and the last
basis vector attains the triangle bound. For V=exp(B−A) this
is at most exp(Σ dʲ |Bⱼ−Aⱼ|)−1 by submultiplicativity. Thus for
coefficient errors bounded by L/Rʲ with R>d the price is at most
exp(Ld/(R−d))−1, independent of the large row m. Translating this
to the weighted row norm with weights m/((m+i)i!) costs at most
1+d/m. For m≥p^(1/10) and d=p^o(1) this factor tends to one.

For Nₘ=binom(n+m−1,m), v=m/(n+m), the forward ratio
Nₘ₊ₖ/(Nₘ nᵏ) is at most (nv)^(−k) by bounding each rising
ratio by (n+m)/m. The backward ratio Nₘ₋ₖ/(Nₘ nᵏ) is at most
n^(−k) by monotonicity, taking negative indices as zero.
These facts alone do not control the high-degree tail of A.

Exact star_power_large.py checks composition and the sharp norm
on 148 columns, plus 402 ratio pairs. The general proof is informal.

In fact the exact row norm is obtained by multiplying each term
of the displayed sum by (m+d)/(m+d−j). For fixed j≥1 the modified
factor at i is the product over r=i−j+1,...,i of
r(m+r)/(m+r−1)=r+1−(m−1)/(m+r−1). Each factor increases with r
for m≥1. Thus the last column again attains the norm.
