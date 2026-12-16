# Unequal endpoint margins for the shifted circle

Let (T_0=.4485705), and let (V_j(t)=\max_{(v,m)\in R_j}(v-m(t-T_0)))
be the lower bound stored at sample (j) for threshold (t). The
adjusted value is (L_j(t,a,b)=V_j(t)+a y_j+b x_j), with
((x_j,y_j)) the unit direction of sample (j). The certificate tests
target and threshold at the same value (t). On an arc with curvature
cap (c>t) and upper width (w<1), write
(s_j=2(L_j-t)/(c-t)) at either endpoint. For nonnegative (s) set

```text
P(s) = sqrt(s) (1 + s/24 + 3s²/640).
```

The inherited unequal-endpoint gate requires both margins to be
nonnegative and (P(\min(2,s_0))+P(\min(2,s_1))\ge w).
When one margin is at least 2, that endpoint suffices since
(P(2)>1>w). Squaring the inequality between a positive rational width
and a sum of square roots gives the exact rational comparison in
`interval_passes`.

The function (P) increases on ([0,2]). Its second derivative on
((0,2)) is (s^{-3/2}(-1/4+s/32+9s^2/512)), which is negative
because the parenthetical expression increases and is negative at 2.
The function (P(\min(2,s))) is therefore concave and nondecreasing
on the nonnegative half-line. Each arc imposes a convex condition on
((a,b)) at fixed (t). The data are invariant under
((x,y)\mapsto(-x,y)), with the order of each reflected arc reversed.
The replay checks this property for every sample row, curvature cap,
and width. Thus feasibility of ((a,b)) implies feasibility of
((a,-b)) and of their midpoint ((a,0)).

For the grid exclusion at (t=.448602291403), take (b=0) and split
the vertical offset at (a=.05361929635). Both endpoints of arc 112
have positive (y), so its margins and gate are monotone increasing
in (a). Both endpoints of arc 269 have negative (y), so its gate
is monotone decreasing in (a). Both arcs fail at the split point.
Arc 112 excludes offsets at or below the split and arc 269 excludes
offsets at or above it, covering every real vertical offset.

For any fixed center, each (L_j(t,a,b)) is nonincreasing in (t)
because all (m\ge 0). The capped margin has the equivalent form

```text
min(2,s_j) = 2 - 2 max(0,c-L_j(t,a,b))/(c-t).
```

It is nonincreasing as (t) increases while (t<c). Thus infeasibility
at the next grid point excludes every larger point up to .449, where
all caps still exceed the target.

From the repository root run
`python3 -B -X utf8 research-campaign/bloch/unequal_affine_center.py`.
The rational center ((a,b)=(.05361929585,0)) is the witness at
(t=.448602291402) across all 508 arcs. This gives a gain of
.000000162532 over the symmetric-margin grid optimum. The upper
exclusion concerns the same fixed sample data and unequal-endpoint
gate. The shifted derivative envelope, sample duals and analytic
interpolation bridge remain assumptions for the lower implication.
This is an exact Python certificate for the shifted branch, with the
separate complementary angular cover and formal Lean promotion still
pending.
