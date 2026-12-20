# An integer walk penalty in the local logarithm estimate

OpenAI Codex. Informal strengthening of triangle_back.md under
the same graph, list and record assumptions. This recovers the
six-triangle condition on all profile 14 records independently
of the realization search in triangle_fixed.md.

## A residual in the Hermite inequality

Write X=A/6 and M=k/200. The spectrum lies in [−M,M] by
nonnegativity of A and the upper spectral bound. Take the
degree-31 Taylor polynomial T of triangle_radau.md with its
quartic interpolant P at double contacts a,b and endpoint M.
For an eigenvalue x the interpolation identity gives

    P(x)−T(x) = (x−a)²(x−b)²(M−x) T[a,a,b,b,M,x].

The fifth divided difference equals the uniform simplex
average of T⁽⁵⁾/120 at convex combinations of these six
arguments. This follows by iteration of the fundamental
theorem of calculus, or by checking monomials using the
simplex integral of a product of powers. For a monomial of
degree l+5, expansion and integration cancel all factorials
and leave the sum of all monomials of degree l in the six
arguments, its fifth divided difference.

On negative inputs z, T⁽⁵⁾/24 is at least 1−5z by the
signs of the remaining terms. On nonnegative inputs it is
at least (1+z)⁻⁵ by the degree-26 Taylor remainder there.
The two lower bounds join to a decreasing convex function.
The mean input is at most (a+b+M)/3. Jensen gives

    T[a,a,b,b,M,x] ≥ 1/(5 Q⁵),    Q=1+max(0,(a+b+M)/3).

Since M−x≤2M and T majorizes the logarithm, the diagonal
price at v can be decreased by at least

    ‖(X−aI)(X−bI)(X−MI)eᵥ‖²/(10 M Q⁵).

## Bounding the norm without knowing the graph

Use this deduction when v lies on no four-cycle. Let d be its
degree, t its triangle count and h the sum of its neighbors'
degrees. Put Z=1200, s=200, i=Za, j=Zb, m=ZM, B=m+i+j and
C=m(i+j)+ij. Multiply the residual vector by Z³.

* At v the coordinate is 2t s³−Bd s²−mij.
* At a neighbor u there are exactly d+deg(u)−1 length-three
  walks to v, since any walk without a reversal makes a
  four-cycle with uv. The neighbor graph is a matching,
  since two adjacent edges there give a four-cycle at v.
  Thus the coordinate is (d+deg(u)−1)s³+Cs minus Bs² if u
  lies in the matching. Minimize the sum of squares over
  all choices of the 2t matched vertices.
* The h−d−2t remaining nonreturning two-step walks reach
  distinct vertices outside the closed neighborhood. Each
  contributes a squared coordinate at least s⁴ times the
  squared distance of B to the nearest multiple of s,
  since its three-step count is an integer.

Divide the resulting squared bound by Z⁶ and round the
price deduction down in trillionths. With the admissible
pairs of triangle_back.md split off f=0 when possible.
For f positive replace the lower bound by at least one
and use the usual admissible slopes. Take the larger price
of the two cases after optimizing contacts separately.
When d≤1 only the zero case is needed.

Run python3 -B triangle_residual.py. Exact Python checks on
all 20411 records raised the conditional counts from 6749 to
7193 on profile 9 and from 3866 to 3871 on profile 14.
These are sufficient comparisons assuming at most five
triangles and the earlier determinant hypotheses. No Lean
promotion of this argument.
