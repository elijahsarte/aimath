# Nested disks for the reciprocal map

OpenAI Codex. Informal analytic lemma for the Goodman project.
Let g be normalized univalent in the disk, a its second Taylor
coefficient and F(Z)=1/g(1/Z)+a. For |Z|=1/t>1,

    |F(Z)−(1−t)Z| ≤ 1+t,    hence    |F(Z)| ≤ 1/t+t.

This improves all nineteen radii used in separated_494.md.
The radial estimate is sharp for every t, as seen at positive
real Z with g(z)=z/(1−z)². No claim of priority is made.

## External input

Use the classical radial Loewner–Kufarev parametric
representation in [Gumenyuk and Hotta, introduction,
equations (1.1)–(1.2)](https://arxiv.org/pdf/1905.08666#page=2).
For every such g one has

    w(z,0)=z,    ∂ₛw=−w p(w,s),    eˢ w(z,s) → g(z)

locally uniformly, with p holomorphic in the disk and
Re p≥0, p(0,s)=1 almost everywhere in time. If initially only
Re p(0,s)=1, multiply w by exp(i∫₀ˢ Im p(0,u)du), rotating
the argument of p inversely and subtracting i Im p(0,s).
This leaves the normalized solution w(z,s)/w′(0,s) unchanged.

By Herglotz representation at almost every time, p is an
average of (1+κw)/(1−κw) over |κ|=1. Let m(s)=p′(0,s)/2
be the mean of κ. Write a(s) for the second coefficient of
eˢ w(z,s). The equation gives a′(s)=−2e^(−s)m(s), and
local uniform convergence gives a(s)→a.

## Disks that shrink along the flow

Fix z=1/Z and write w=w(z,s), r=|w|. The ODE keeps
0<r≤t<1 on every finite time interval. Form the disk with
center C(s) and radius B(s) given by

    C(s)=a(s)+e^(−s)(1−r)/w,     B(s)=e^(−s)(1+r).

We show |C′|≤−B′ almost everywhere. Both derivatives at a
given state depend affinely over the reals on the driving
measure, so it suffices by the triangle inequality to use
one atom κ at that state. Put

    w=r exp(iψ),     v=κ exp(iψ),     x=Re v,
    d=|1−rv|²=1+r²−2rx.

Then r′=−r(1−r²)/d, and direct differentiation gives

    eˢ d exp(iψ) C′ = 1−r² + 2r(v−1)(v−r) = A,
    −eˢ d B′ = (1+r)d+r(1−r²) = b > 0.

The decisive cancellation is

    b²−|A|² = 4r(1−x²)(1−r)(r²+r+2) ≥ 0.

Indeed Re A=1+r²+2r(2x²−1)−2r(1+r)x and
Im A=2r(2x−1−r) Im v. This proves the derivative bound.
Integration on any finite interval proves inclusion of
the later closed disk in the earlier one. As s→∞, B(s)→0
and C(s)→a+1/g(z). At s=0 the center is (1−t)Z and
radius 1+t, proving the assertion.

## Verification status

Run python3 -B separated_loewner.py. Both sides of the
cancellation identity are polynomials of degree at most
four in each of r,x after b=(1+r)(1+r−2rx) is expanded.
Exact evaluation on a five-by-five product grid suffices by
interpolation. The script also checks the nineteen strict
radius improvements. These checks do not formalize the
Loewner representation or the analytic argument in Lean.
